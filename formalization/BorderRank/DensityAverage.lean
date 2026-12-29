import BorderRank.DensityMean

/-! # Appendix D. The universal lower bound on the geometric mean

Pair 2j with 2j+1. Counting through 2m+1 has two benefits. Both entries
of a pair use the same outer index j, and the last octave has harmonic
weight at least log 2 with no asymptotic error.
-/
namespace BorderRank.Density
open Finset Filter
open scoped Classical
noncomputable section

variable {m j : ℕ} {c A B D C : ℝ} {b g : ℕ → ℝ}

/-- A summable upper bound, written as an explicit telescoping difference. -/
theorem power_difference (hc : 0 < c) (hj : 1 ≤ j) :
    (1 : ℝ) / ((j:ℝ)^c * j) ≤
    (2 * (2:ℝ)^c / c) * (1 / ((j:ℝ)^c) - 1 / (((j:ℝ)+1)^c)) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have hd : c / (j+1:ℝ) ≤ ((j:ℝ)+1)^c / (j:ℝ)^c - 1 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < ((j:ℝ)+1)^c / (j:ℝ)^c by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow hp] at h
    rw [div_eq_mul_one_div]
    nlinarith [(log_step hj).1]
  have hl : 1 / ((j:ℝ)+1)^c * (c / (j+1:ℝ)) ≤
      1 / ((j:ℝ)^c) - 1 / (((j:ℝ)+1)^c) := by
    apply le_trans (mul_le_mul_of_nonneg_left hd
      (show (0:ℝ) ≤ 1 / ((j:ℝ)+1)^c by positivity))
    exact le_of_eq (by field_simp)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  have hpp : ((j:ℝ)+1)^c * (j+1:ℝ) ≤ (2*j:ℝ)^c * (2*j:ℝ) := by
    have h : (j:ℝ)+1 ≤ 2*j := by linarith
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) h hc.le) h
      (by positivity) (by positivity)
  rw [Real.mul_rpow (by norm_num) hp.le] at hpp
  field_simp
  linarith

def HalfCost (g b : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → g (2*j) ≤ (g j + D)*b j ∧ g (2*j+1) ≤ (g j + D)*b (j+1)

theorem log_budget (hD : 0 ≤ D)
    (hg : 1 ≤ g j) (hs : (j:ℝ)^c ≤ A*g j) (hj : 1 ≤ j) :
    Real.log (g j + D) ≤ Real.log (g j) + A*D / (j:ℝ)^c := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hg' : 0 < g j := by linarith
  have hx := Real.log_le_sub_one_of_pos (show 0 < (g j+D) / g j by positivity)
  rw [Real.log_div (by positivity) hg'.ne', add_div, div_self hg'.ne'] at hx
  have hd : D / g j ≤ A*D / (j:ℝ)^c := by
    rw [div_le_div_iff₀ hg' (by positivity)]
    nlinarith
  linarith

/-- Fitting one pair into the harmonic weights. -/
theorem pair_budget (hB : 0 < B) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ 1/2)
    (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*g j)
    (hu : ∀ j : ℕ, 1 ≤ j → b j ≤ B*Real.sqrt j)
    (ho : HalfCost g b D) (hj : 1 ≤ j) :
    Real.log (g (2*j)) / ↑(2*j) + Real.log (g (2*j+1)) / ↑(2*j+1) ≤
      Real.log (g j) / j + Real.log (b j) / (2*(j:ℝ)) +
      Real.log (b (j+1)) / (2*((j:ℝ)+1)) +
      (A*D+B) * (1 / ((j:ℝ)^c * j)) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have hgj := hg j hj
  have hbj := hb j hj
  have hbj' := hb (j+1) (by omega)
  have hlog := log_budget hD hgj (hs j hj) hj
  have hge := Real.log_le_log (zero_lt_one.trans_le (hg (2*j) (by omega))) (ho j hj).1
  have hgo := Real.log_le_log (zero_lt_one.trans_le (hg (2*j+1) (by omega))) (ho j hj).2
  rw [Real.log_mul (by linarith) (by linarith)] at hge hgo
  have hu' := (Real.log_le_self (show 0 ≤ b (j+1) by linarith)).trans (hu (j+1) (by omega))
  rw [Nat.cast_succ] at hu'
  have hcost : Real.log (b (j+1)) * (j:ℝ)^c ≤ B*(j+1:ℝ) := by
    have hpow : (j:ℝ)^c ≤ Real.sqrt (j+1:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hj' hc').trans
        (Real.rpow_le_rpow hp.le (by linarith) (by norm_num))
    calc
      _ ≤ B * Real.sqrt (j+1:ℝ) * Real.sqrt (j+1:ℝ) := mul_le_mul hu' hpow
        (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  have hε : Real.log (b (j+1)) / (2*(j:ℝ)) ≤
      Real.log (b (j+1)) / (2*((j:ℝ)+1)) + B * (1 / ((j:ℝ)^c * j)) := by
    field_simp
    linarith [show 0 ≤ B*(j+1:ℝ) by positivity]
  have hodd : 0 ≤ Real.log (g (2*j+1)) := Real.log_nonneg (hg _ (by omega))
  push_cast
  calc
    _ ≤ (Real.log (g j + D) + Real.log (b j)) / (2*(j:ℝ)) +
        (Real.log (g j + D) + Real.log (b (j+1))) / (2*(j:ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right hge (by positivity))
        ((div_le_div_of_nonneg_left hodd (by positivity : (0:ℝ) < 2*j) (by linarith : 2*(j:ℝ) ≤ 2*j+1)).trans
          (div_le_div_of_nonneg_right hgo (by positivity)))
    _ = Real.log (g j + D) / j + Real.log (b j) / (2*(j:ℝ)) +
        Real.log (b (j+1)) / (2*(j:ℝ)) := by ring
    _ ≤ _ := by
      have hs' := div_le_div_of_nonneg_right hlog hp.le
      rw [add_div, div_div] at hs'
      rw [show A*D / ((j:ℝ)^c * j) = A*D * (1/((j:ℝ)^c*j)) by ring] at hs'
      linarith

theorem F_succ (b : ℕ → ℝ) (m : ℕ) :
    F b (m+1) = F b m + Real.log (b (m+1)) / (m+1:ℝ) := by
  unfold F
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), Nat.cast_succ]

/-- Summing the local estimate, retaining both endpoint corrections. -/
theorem paired_sum (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ 1/2)
    (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*g j)
    (hu : ∀ j : ℕ, 1 ≤ j → b j ≤ B*Real.sqrt j)
    (ho : HalfCost g b D) (m : ℕ) :
    F g (2*m+1) ≤ F g m + F b m +
      Real.log (b (m+1)) / (2*((m:ℝ)+1)) + Real.log (g 1) +
      (A*D+B) * (2 * (2:ℝ)^c / c) * (1 - 1 / (((m:ℝ)+1)^c)) := by
  induction m with
  | zero =>
    have h1 := Real.log_nonneg (hb 1 le_rfl)
    simp [F]
    linarith
  | succ m ih =>
    have hl := pair_budget hB hD hc hc' hb hg hs hu ho (show 1 ≤ m+1 by omega)
    have hd := mul_le_mul_of_nonneg_left (power_difference hc (show 1 ≤ m+1 by omega))
      (show 0 ≤ A*D+B by positivity)
    rw [Nat.mul_succ, F_succ g (2*m+2), F_succ g (2*m+1), F_succ g m, F_succ b m]
    rw [Nat.mul_succ] at hl
    push_cast at hl hd ⊢
    rw [show 2 * (m:ℝ)+1+1 = 2*m+2 by ring]
    have heq : Real.log (b (m+1)) / ((m:ℝ)+1) =
        2 * (Real.log (b (m+1)) / (2*((m:ℝ)+1))) := by field_simp
    linarith only [ih, hl, hd, heq]

theorem terminal_octave (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ 1/2)
    (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*g j)
    (hu : ∀ j : ℕ, 1 ≤ j → b j ≤ B*Real.sqrt j)
    (ho : HalfCost g b D) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ m : ℕ,
      ∑ j ∈ Icc (m+1) (2*m+1), Real.log (g j) / j ≤ F b m + T := by
  have hlog := Real.log_nonneg (hg 1 le_rfl)
  refine ⟨B + Real.log (g 1) + (A*D+B) * (2 * (2:ℝ)^c / c), by positivity, fun m => ?_⟩
  have hp := paired_sum hA hB hD hc hc' hb hg hs hu ho m
  have hsplit : F g m + ∑ j ∈ Icc (m+1) (2*m+1), Real.log (g j) / j = F g (2*m+1) := by
    unfold F
    simp only [← Ico_add_one_right_eq_Icc]
    exact sum_Ico_consecutive _ (by omega) (by omega)
  have hu' := (Real.log_le_self (zero_le_one.trans (hb (m+1) (by omega)))).trans
    (hu (m+1) (by omega))
  rw [Nat.cast_succ] at hu'
  have hx : Real.log (b (m+1)) / (2*((m:ℝ)+1)) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    apply hu'.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
  have hpos : 0 ≤ (A*D+B) * (2 * (2:ℝ)^c / c) * (1 / (((m:ℝ)+1)^c)) := by positivity
  linarith only [hsplit,hx,hp,hpos]

theorem harmonic_octave (m : ℕ) :
    Real.log 2 ≤ ∑ j ∈ Icc (m+1) (2*m+1), (1:ℝ) / j := by
  have hsum : ∀ n : ℕ, m ≤ n → Real.log ((n:ℝ)+1) - Real.log ((m:ℝ)+1) ≤
      ∑ j ∈ Icc (m+1) n, (1:ℝ) / j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega : m+1 ≤ n+1), Nat.cast_succ]
      have hl := (log_step (show 1 ≤ n+1 by omega)).2
      rw [Nat.cast_succ] at hl
      linarith
  have hl := hsum (2*m+1) (by omega)
  push_cast at hl
  rw [show 2*(m:ℝ)+1+1 = 2*(m+1) by ring, Real.log_mul (by norm_num) (by positivity)] at hl
  linarith

theorem log_octave (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hsum : Moment (fun j => 1 / g j ^ 2) C) :
    Real.log 2 * (Real.log m - Real.log (loss m)) ≤
      2 * (∑ j ∈ Icc (m+1) (2*m+1), Real.log (g j) / j) + 2*C := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < loss m := by linarith [loss_ge_two hm]
  have he : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hneg : Real.log m ≤ Real.log (loss m)
  · have h₀ : 0 ≤ ∑ j ∈ Icc (m+1) (2*m+1), Real.log (g j) / j := by
      apply sum_nonneg
      intro j hj
      exact div_nonneg (Real.log_nonneg (hg j (by have := mem_Icc.mp hj; omega))) (by positivity)
    exact (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hneg)).trans (by positivity)
  let S := Icc (m+1) (2*m+1)
  have hlog : Real.log (2 + ((2*m+1:ℕ):ℝ)) ≤ 2 * loss m := by
    have h₁ := log_le_loss (show 1 ≤ 2*m+1 by omega)
    have h₂ : Real.log ((2*m+1:ℕ):ℝ) ≤ 2 + Real.log m := by
      have h : (1:ℝ) ≤ m := by exact_mod_cast hm
      calc
        _ ≤ Real.log (3 * m) := by
          apply Real.log_le_log (by positivity)
          push_cast
          linarith
        _ = Real.log 3 + Real.log m := Real.log_mul (by norm_num) hp.ne'
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
    unfold loss at *
    linarith [Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)]
  have hsmall : (∑ j ∈ S, 1 / g j ^ 2) / loss m ≤ 2*C := by
    rw [div_le_iff₀ hpos]
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (show 1 ≤ m+1 by omega) (le_refl (2*m+1))) (fun _ _ _ => by positivity))
    exact (hsum _ (by omega)).trans (by nlinarith)
  calc
    _ ≤ (∑ j ∈ S, (1:ℝ)/j) * (Real.log m - Real.log (loss m)) :=
      mul_le_mul_of_nonneg_right (harmonic_octave m) (by linarith)
    _ ≤ ∑ j ∈ S, (2 * (Real.log (g j) / j) + 1 / g j^2 / loss m) := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      have hj' := (mem_Icc.mp hj).1
      have hj₁ : 1 ≤ j := by omega
      have hlj := Real.log_le_log hp (show (m:ℝ) ≤ j by exact_mod_cast (show m ≤ j by omega))
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_div_of_nonneg_right (show Real.log m - Real.log (loss m) ≤ Real.log j - Real.log (loss m) by linarith) (by positivity)).trans
        (weighted_log_lower (zero_lt_one.trans_le (hg _ hj₁)) hpos hj₁)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add le_rfl
      simp only [div_eq_mul_inv, ← sum_mul] at hsmall ⊢
      exact hsmall

/-- Finite form of the universal bound on the mean. -/
theorem universal_mean_finite (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hC : 0 ≤ C)
    (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*g j)
    (hu : ∀ j : ℕ, 1 ≤ j → b j ≤ B*Real.sqrt j)
    (ho : HalfCost g b D)
    (hsum : Moment (fun j => 1 / g j ^ 2) C) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ m : ℕ, 1 ≤ m →
      Real.log 2 * (Real.log m - Real.log (loss m)) ≤ 2 * F b m + T := by
  obtain ⟨T,hT,hpaired⟩ := terminal_octave hA hB hD hc hc' hb hg hs hu ho
  refine ⟨2*T+2*C, by positivity, fun m hm => ?_⟩
  linarith [hpaired m,log_octave hC hm hg hsum]

/-- The first assertion of Theorem 1.2, in liminf form. -/
theorem universal_mean (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hC : 0 ≤ C)
    (hb : ∀ j : ℕ, 1 ≤ j → 1 ≤ b j)
    (hg : ∀ j : ℕ, 1 ≤ j → 1 ≤ g j)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*g j)
    (hu : ∀ j : ℕ, 1 ≤ j → b j ≤ B*Real.sqrt j)
    (ho : HalfCost g b D)
    (hsum : Moment (fun j => 1 / g j ^ 2) C)
    {x : ℝ} (hx : x < Real.sqrt 2) :
    ∀ᶠ m : ℕ in atTop, x ≤ mean b m := by
  by_cases h1 : x ≤ 1
  · refine Eventually.of_forall (fun m => h1.trans ?_)
    apply Real.one_le_exp_iff.mpr
    unfold F Z
    apply div_nonneg
    · exact sum_nonneg fun j hj =>
        div_nonneg (Real.log_nonneg (hb _ (mem_Icc.mp hj).1)) (by positivity)
    · exact sum_nonneg fun j _ => by positivity
  have hx' : 0 < x := by linarith
  have hx₀ := Real.log_nonneg (le_of_lt (lt_of_not_ge h1))
  have h₁ := Real.log_lt_log hx' hx
  rw [Real.log_sqrt (by norm_num)] at h₁
  let d := Real.log 2 - 2 * Real.log x
  have hd : 0 < d := by unfold d; linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T,hT,ht⟩ := universal_mean_finite hA hB hD hc hc' hC hb hg hs hu ho hsum
  filter_upwards [eventually_ge_atTop 1,
    loss_eventually_le_rpow 0 (show 0 < d/(2*Real.log 2) by positivity),
    log_nat_atTop.eventually (eventually_ge_atTop ((2 * T + 4 * Real.log x)/d))]
    with m hm hsmall hlarge
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hz : 0 < Z m := zero_lt_one.trans_le (one_le_Z hm)
  have hℓ := Real.log_le_log (show 0 < loss m by linarith [loss_ge_two hm])
    ((max_le_iff.mp hsmall).2)
  rw [Real.log_rpow hp, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hℓ
  rw [div_le_iff₀ hd] at hlarge
  unfold d at hℓ hlarge
  rw [mean, ← Real.log_le_iff_le_exp hx', le_div_iff₀ hz]
  linarith only [ht m hm, hℓ, hlarge, mul_le_mul_of_nonneg_left (Z_le hm) hx₀]

end
end BorderRank.Density
