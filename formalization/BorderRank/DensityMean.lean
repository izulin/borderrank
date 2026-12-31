import BorderRank.DensityShift

/-!
# Appendix D. A cheap square forces large mean batch cost

Here b is the least overhead for a size-j batch containing at most the
asymptotic rank many products, and g is the one-product overhead.
The clipping argument below gives the sharp power δ² without replacing a
sum by an integral.
-/

namespace BorderRank.Density
open Finset Filter
open scoped Classical
noncomputable section

def Z (m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, (1:ℝ) / j
def F (b : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, Real.log (b j) / j
def mean (b : ℕ → ℝ) (m : ℕ) : ℝ := Real.exp (F b m / Z m)

variable {m j : ℕ} {L C : ℝ} {b g : ℕ → ℝ}

theorem one_le_Z (hm : 1 ≤ m) : 1 ≤ Z m := by
  have hl := Finset.single_le_sum (s := Icc 1 m) (f := fun j : ℕ => (1:ℝ) / j)
    (fun _ _ => by positivity) (mem_Icc.mpr ⟨le_rfl,hm⟩)
  simpa [Z] using hl

theorem log_le_Z (hm : 1 ≤ m) : Real.log m ≤ Z m :=
  (Real.log_le_log (show (0:ℝ) < m by exact_mod_cast hm)
    (show (m:ℝ) ≤ m+1 by linarith)).trans (harmonic_lower m)

theorem log_step (hm : 1 ≤ m) :
    1 / ((m:ℝ)+1) ≤ Real.log ((m:ℝ)+1) - Real.log m ∧
    Real.log ((m:ℝ)+1) - Real.log m ≤ 1 / (m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at h₁
  rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at h₂
  rw [show (m:ℝ)/(m+1) = 1 - 1/(m+1:ℝ) by field_simp; ring] at h₁
  constructor <;> linarith

theorem Z_le (hm : 1 ≤ m) : Z m ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm' : 1 ≤ m
    · unfold Z
      rw [sum_Icc_succ_top hm, Nat.cast_succ]
      have hh := ih hm'
      unfold Z at hh
      linarith [(log_step hm').1]
    · have hz : m = 0 := by omega
      simp [hz, Z]

/-- The logarithmic mean requirement is an inequality on a single product
of powers of the batch costs. -/
theorem mean_eq_prod (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j) (m : ℕ) :
    mean b m = (∏ j ∈ Icc 1 m, b j ^ ((1:ℝ) / j)) ^ (1 / Z m) := by
  have hh (j : ℕ) (hj : j ∈ Icc 1 m) : 0 < b j :=
    lt_of_lt_of_le zero_lt_one (hb j (mem_Icc.mp hj).1)
  have hp : 0 < ∏ j ∈ Icc 1 m, b j ^ ((1:ℝ) / j) :=
    prod_pos (fun j hj => Real.rpow_pos_of_pos (hh j hj) _)
  rw [Real.rpow_def_of_pos hp, Real.log_prod (fun j hj =>
    (Real.rpow_pos_of_pos (hh j hj) _).ne')]
  unfold mean F
  congr 1
  rw [mul_one_div]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Real.log_rpow (hh j hj)]
  ring

/-- The pointwise bound used both on a terminal octave and for
the consequence of a cheap square. -/
theorem weighted_log_lower {x : ℝ} (hx : 0 < x) (hL : 0 < L) (hj : 1 ≤ j) :
    (Real.log j - Real.log L) / j ≤ 2 * (Real.log x / j) + 1 / x^2 / L := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have ht := Real.log_le_self (show 0 ≤ (j:ℝ)/(L*x^2) by positivity)
  rw [Real.log_div hp.ne' (by positivity), Real.log_mul hL.ne' (by positivity),
    Real.log_pow, Nat.cast_ofNat] at ht
  field_simp at ht ⊢
  linarith

/-- Control the top edge in a right Riemann sum for the clipped log. -/
theorem clipped_step (hL : 1 ≤ L) (hj : 1 ≤ j) :
    (max 0 (Real.log (j+1:ℝ) - Real.log L))^2 -
      (max 0 (Real.log j - Real.log L))^2 ≤
      2 * max 0 (Real.log (j+1:ℝ) - Real.log L) / (j+1:ℝ) + 2 / (j:ℝ) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  let X := max 0 (Real.log (j+1:ℝ) - Real.log L)
  let Y := max 0 (Real.log j - Real.log L)
  have hx : 0 ≤ X := le_max_left _ _
  have hu : X ≤ j+1 := max_le (by positivity)
    (by linarith [Real.log_nonneg hL, Real.log_le_self (show 0 ≤ (j+1:ℝ) by positivity)])
  have hd : X ≤ Y + 1/j := by
    have hy : 0 ≤ Y := le_max_left _ _
    apply max_le (by positivity)
    have h : Real.log j - Real.log L ≤ Y := le_max_right _ _
    linarith [(log_step hj).2]
  change X^2 - Y^2 ≤ 2*X / (j+1:ℝ) + 2 / (j:ℝ)
  calc
    _ ≤ 2*X * (1/(j:ℝ)) := by nlinarith [sq_nonneg (X-Y), mul_le_mul_of_nonneg_left hd hx]
    _ ≤ _ := by field_simp; linarith

/-- Summing the clipped pointwise test yields the squared logarithm with
an explicit error at finite m. -/
theorem clipped_log_sum (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (max 0 (Real.log m - Real.log L))^2 ≤
      4 * F b m + 2 * (∑ j ∈ Icc 1 m, 1 / b j^2) / L + 4 * Z m := by
  have hL' : 0 < L := by linarith
  induction m with
  | zero => omega
  | succ j ih =>
    have hjp : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have hb' := hb (j+1) hm
    have hb'' : 0 < b (j+1) := by linarith
    have hlog : 0 ≤ Real.log (b (j+1)) := Real.log_nonneg hb'
    by_cases hj : 1 ≤ j
    · have hx : max 0 (Real.log (j+1:ℝ) - Real.log L) / (j+1:ℝ) ≤
          2 * (Real.log (b (j+1)) / (j+1:ℝ)) + 1 / b (j+1)^2 / L := by
        rw [div_le_iff₀ hjp]
        apply max_le (by positivity)
        rw [← div_le_iff₀ hjp]
        simpa only [Nat.cast_succ] using weighted_log_lower hb'' hL' hm
      have hstep := clipped_step hL hj
      have hp : (0:ℝ) < j := by exact_mod_cast hj
      have hfrac : 2 / (j:ℝ) ≤ 4 * (1 / (j+1:ℝ)) := by
        field_simp
        linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]
      have hi := ih hj
      unfold Z F at hi ⊢
      rw [sum_Icc_succ_top hm, sum_Icc_succ_top hm, sum_Icc_succ_top hm, Nat.cast_succ,
        mul_add 2, add_div]
      simp only [mul_div_assoc] at hstep hi ⊢
      linarith
    · have hz : j = 0 := by omega
      subst j
      simp [Z,F,max_eq_left (neg_nonpos.mpr (Real.log_nonneg hL))]
      have := Real.log_nonneg (hb 1 le_rfl)
      positivity

/-- The reciprocal bound obtained by applying the conversion theorem at the
actual size-m rank. -/
def MeanMoment (g b : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Icc 1 m, 1 / b j ^ 2 ≤
    C * g m ^ 2 * Real.log (2 + m)

/-- Finite form of Theorem 3.2(i), valid even for δ≥1/2 if the antecedent
can hold. The multiplicative constant is explicit. -/
theorem saving_forces_large_mean (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hc : 0 ≤ C) (ht : MeanMoment g b C) (hm : 1 ≤ m) (hg : 1 ≤ g m)
    {δ : ℝ} (hδ : 0 < δ) (hsave : g m ≤ (m:ℝ)^((1:ℝ)/2-δ)) :
    Real.exp (-(δ^2 + 3*C/2 + 1)) * (m:ℝ)^(δ^2) ≤ mean b m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : 0 < g m := zero_lt_one.trans_le hg
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hz : 0 < Z m := zero_lt_one.trans_le (one_le_Z hm)
  have hx := Real.log_le_log hp' hsave
  rw [Real.log_rpow hp] at hx
  have hl : 2 * δ * Real.log m ≤ max 0 (Real.log m - Real.log (g m ^ 2)) := by
    apply le_max_of_le_right
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hl 2
  have hsum := clipped_log_sum hb (show 1 ≤ g m ^ 2 by nlinarith) hm
  have hcost : 2 * (∑ j ∈ Icc 1 m, 1 / b j^2) / g m ^ 2 ≤ 6 * C * Z m := by
    have hlog' : Real.log (2 + (m:ℝ)) ≤ 3 * Z m := by
      apply (log_le_loss hm).trans
      unfold loss
      linarith [one_le_Z hm, log_le_Z hm]
    calc
      _ ≤ 2 * (C * g m ^ 2 * Real.log (2 + m)) / g m ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht m hm) (by norm_num))
          (sq_nonneg _)
      _ = 2 * C * Real.log (2 + m) := by field_simp
      _ ≤ _ := by nlinarith
  have hlog' : (Real.log m - 1) * Z m ≤ Real.log m ^ 2 := by
    nlinarith [Z_le hm, log_le_Z hm]
  have hδ' := mul_le_mul_of_nonneg_left hlog' (sq_nonneg δ)
  rw [mean, Real.rpow_def_of_pos hp, ← Real.exp_add, Real.exp_le_exp, le_div_iff₀ hz]
  linarith

/-- If the batch geometric mean is subpolynomial, every fixed power
saving on a square eventually fails. -/
theorem subpolynomial_mean (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hc : 0 ≤ C) (ht : MeanMoment g b C)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^((1:ℝ)/2-δ) < g m := by
  filter_upwards [hmean (δ^2/2) (by positivity), eventually_ge_atTop 1,
    log_nat_atTop.eventually (eventually_gt_atTop ((δ^2 + 3*C/2 + 1) / (δ^2 / 2)))]
    with m hi hm hl
  by_contra! hsave
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have he := (saving_forces_large_mean hb hc ht hm (hg m hm) hδ hsave).trans hi
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add,
    Real.exp_le_exp] at he
  rw [div_lt_iff₀ (by positivity)] at hl
  linarith

end
end BorderRank.Density
