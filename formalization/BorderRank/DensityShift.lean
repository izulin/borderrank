import BorderRank.DensityUncap

/-! # From batch substitution to simultaneous density estimates -/

namespace BorderRank.Density
open Finset
open scoped Classical
noncomputable section

/-- Normalized cost after using a batch of r at the scalar positions
of a formula for index i. The second summand pays for padding. -/
def BatchCost (w : ℝ) (a : ℕ) (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r →
    H (j+i) a ≤ (H i 1 + r / ((a:ℝ) * Real.exp (w*i))) * H j r

/-- Substitution at tensor ranks with ceilings entails the normalized
law. No estimate of the overhead is necessary at this step. -/
theorem normalize_cost {a : ℕ} {w : ℝ} {R : ℕ → ℕ → ℕ}
    (ha : 1 ≤ a)
    (hsub : ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r →
      R (j+i) a ≤ ⌈((a:ℝ) * R i 1) / r⌉₊ * R j r) :
    BatchCost w a (fun j r => R j r / ((r:ℝ) * Real.exp (w*j))) := by
  intro i j r hi hj hr
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ ((a:ℝ)*R i 1)/r by positivity)
  have hrj : (R (j+i) a : ℝ) ≤ (((a:ℝ) * R i 1) / r + 1) * R j r := by
    apply le_trans ((Nat.cast_le (α := ℝ)).mpr (hsub i j r hi hj hr))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hceil.le (by positivity)
  dsimp only
  rw [Nat.cast_one, one_mul, Nat.cast_add, mul_add, Real.exp_add]
  apply le_trans (div_le_div_of_nonneg_right hrj (by positivity))
  apply le_of_eq
  field_simp

theorem shift_from_cost {a : ℕ} {w b B : ℝ} {H : ℕ → ℕ → ℝ} {G : ℕ → ℝ}
    (ha : 1 ≤ a) (hw : 0 < w) (hb : 0 < b) (hB : 0 ≤ B)
    (hg : ∀ n : ℕ, 1 ≤ n → G n ≤ H n a)
    (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hu : ∀ i : ℕ, 1 ≤ i → H i 1 ≤ B * Real.sqrt (1 + b*i))
    (hsub : BatchCost w a H) :
    BatchShift w b (B * Real.sqrt (1 + 4*b + 2/w) + 1) a G H := by
  intro j r hj hr i hi
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hi' : 1 ≤ i := (Nat.le_add_right _ _).trans hi₁
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : 0 ≤ excess r a := le_max_left _ _
  have hshift : r / ((a:ℝ) * Real.exp (w*i)) ≤ 1 := by
    have hlog : Real.log ((r:ℝ)/a) ≤ w*i := by
      apply le_trans (le_max_right _ _ : Real.log ((r:ℝ)/a) ≤ excess r a)
      rw [mul_comm, ← div_le_iff₀ hw, ← Nat.ceil_le]
      exact (Nat.le_add_left _ _).trans hi₁
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ ha'] at hlog
    rwa [div_le_iff₀ (by positivity), one_mul, mul_comm (a:ℝ)]
  have hiu : (i:ℝ) ≤ 4 + 2 * (excess r a / w) := by
    unfold offset at hi₂
    have h₁ := (Nat.cast_le (α := ℝ)).mpr hi₂
    push_cast at h₁
    linarith [Nat.ceil_lt_add_one (div_nonneg he hw.le)]
  have hsqrt : Real.sqrt (1+b*i) ≤
      Real.sqrt (1 + 4*b + 2/w) * Real.sqrt (1 + b * excess r a) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 1 + b*(4 + 2*(excess r a / w)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hiu hb.le) _
      _ ≤ _ := by
        have h₁ : 0 ≤ 2/w := by positivity
        have h₂ : 0 ≤ (1+4*b) * (b * excess r a) := by positivity
        rw [show b*(4 + 2 * (excess r a / w)) = 4*b + (2/w)*(b*excess r a) by ring]
        nlinarith only [h₁,h₂]
  apply le_trans (hg _ (by omega))
  apply le_trans (hsub i j r hi' hj hr)
  apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (hh j r hj hr))
  rw [add_mul, one_mul, mul_assoc]
  apply add_le_add ((hu i hi').trans (mul_le_mul_of_nonneg_left hsqrt hB))
  apply hshift.trans
  simp [mul_nonneg hb.le he]

/-- All-size uniform maximal batch lower bounds at dyadic cutoffs,
from only the one-square second moment, the upper bound, and padding. -/
theorem square_density {w B C : ℝ} {H : ℕ → ℕ → ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hu : ∀ i : ℕ, 1 ≤ i → H i 1 ≤ B * Real.sqrt i)
    (hm : ∀ J M : ℕ, 1 ≤ J →
      ∑ n ∈ Ico J (J+M), 1 / H n 1 ^ 2 ≤ C * Real.log (1 + M))
    (hsub : BatchCost w 1 H) :
    ∃ L : ℝ, 0 < L ∧ ∀ K : ℕ, 1 ≤ K →
    9 * K ≤ 10 * ((Icc 1 K).filter fun k =>
      9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good H j L).card).card := by
  have hs := shift_from_cost (a := 1) le_rfl hw zero_lt_one hB
    (fun j _ => le_refl (H j 1)) hh
    (fun i hi => (hu i hi).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by simp)) hB)) hsub
  obtain ⟨E,hE,hM⟩ := square_moment hw hC hh hm hs
  refine ⟨Real.sqrt (600*((2+w⁻¹+(B*Real.sqrt (1+4*1+2/w)+1)^2)*(1+6*C))),
    by positivity, fun _ hK =>
    dyadic_density hE (by positivity) hM (by positivity) ?_ hK⟩
  exact (Real.sq_sqrt (by positivity)).ge

end
end BorderRank.Density
