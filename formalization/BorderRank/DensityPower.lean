import BorderRank.DensityCells
import BorderRank.Rectangle

/-! # Crop every real scale to the preceding dyadic scale -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Exceptional
open MeasureTheory Real Filter Set Tripod
open scoped Classical
universe u

theorem logtwo : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem logtwo_pos : 0 < log 2 := log_pos (by norm_num)

def scale (a : ℝ) := a/log 2
def below (a t : ℝ) := ⌊scale a * t⌋₊

variable {a t q : ℝ}

theorem scale_pos (ha : 0 < a) : 0 < scale a := div_pos ha logtwo_pos

theorem below_large (ha : 0 < a) : Tendsto (below a) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop ((n:ℝ)/scale a)] with t ht
  exact Nat.le_floor (by rw [mul_comm];exact (div_le_iff₀ (scale_pos ha)).mp ht)

theorem below_est (ha : 0 < a) (ht : 0 < t) :
    let j := below a t
    j * log 2 ≤ a*t ∧ a*t ≤ j * log 2 + log 2 ∧
      t ≤ (2/scale a)*M (Nat.log 2 j) := by
  intro j
  have hs := scale_pos ha
  have hl := logtwo_pos
  have h₁ : (j:ℝ) ≤ scale a*t := Nat.floor_le (by positivity)
  have h₂ : scale a*t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have he : scale a*t*log 2 = a*t := by unfold scale;field_simp
  refine ⟨by linarith only [he,mul_le_mul_of_nonneg_right h₁ hl.le],
    by linarith only [he,mul_lt_mul_of_pos_right h₂ hl],?_⟩
  have h₃ : (j:ℝ)+1 ≤ 2*M (Nat.log 2 j) := by
    have h₄ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    rw [pow_succ'] at h₄
    unfold M
    exact_mod_cast Nat.succ_le_iff.mpr h₄
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith

theorem log_bound (ha : 0 < a) (ht : 0 < t) (ht' : 1 ≤ log t)
    (hl : log (scale a) ≤ log t) :
    poly (Nat.log 2 (below a t)) ≤ 6*log t := by
  have hs := scale_pos ha
  let j := below a t
  let k := Nat.log 2 j
  by_cases h : 1 ≤ j
  · have h₁ : M k ≤ j := by
      unfold M k
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : j ≠ 0)
    have h₂ : (j:ℝ) ≤ scale a*t := Nat.floor_le (by positivity)
    have h₃ := log_le_log (M_pos k) (h₁.trans h₂)
    rw [M,log_pow,log_mul hs.ne' ht.ne'] at h₃
    change (k:ℝ)+1 ≤ 6*log t
    linarith only [h₃,hl,ht',mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (α:=ℝ) k)]
  · have hj : j = 0 := by omega
    change poly (Nat.log 2 j) ≤ _
    simp only [hj,Nat.log_zero_right,poly,Nat.cast_zero]
    linarith

theorem threshold_est (ha : 0 < a) (ht : 0 < t) (ht' : 1 ≤ log t)
    (hl : log (scale a) ≤ log t) (hq : 1 ≤ q) (A : ℕ) :
    t^(1/(2*q)) ≤ (2/scale a)^(1/(2*q)) * 6^A * (log t)^A *
      threshold (Nat.log 2 (below a t)) A q := by
  have hs := scale_pos ha
  have hp := zero_lt_one.trans_le hq
  let k := Nat.log 2 (below a t)
  have hm := M_pos k
  have h₁ := Real.rpow_le_rpow ht.le (below_est ha ht).2.2
    (by positivity : 0 ≤ 1/(2*q))
  rw [Real.mul_rpow (by positivity) hm.le] at h₁
  have h₂ : M k ^ (1/(2*q)) = (√(M k))^(1/q) := by
    rw [sqrt_eq_rpow,← Real.rpow_mul hm.le]
    congr 1
    ring
  change t^(1/(2*q)) ≤ (2/scale a)^(1/(2*q)) * M k ^ (1/(2*q)) at h₁
  rw [h₂] at h₁
  have h₃ : poly k ^ A ≤ 6^A * (log t)^A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (poly_pos _).le (log_bound ha ht ht' hl) A
  apply h₁.trans
  unfold threshold
  change _ ≤ _ * ((√(M k))^(1/q) / poly k ^ A)
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (poly_pos k) _)]
  linarith only [mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ (2/scale a)^(1/(2*q)) * (√(M k))^(1/q))]

variable {w : ℝ}

theorem crop_power (ha : 0 < a) (hq : 1 ≤ q) (hw : 0 ≤ w)
    {R : ℝ → ℝ} (hr : Monotone R) {A : ℕ}
    (h : ∀ᶠ j : ℕ in atTop, threshold (Nat.log 2 j) A q <
      R (j*log 2) / exp (j*log 2*w)) :
    ∀ᶠ t : ℝ in atTop, exp (a*t*w) * t^(1/(2*q)) / (log t)^(A+1) ≤ R (a*t) := by
  let C := (2/scale a)^(1/(2*q)) * 6^A
  filter_upwards [(below_large ha).eventually h,
    eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (log (scale a))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (exp (log 2*w)*C))]
    with t hj ht ht' hl hc
  let j := below a t
  let u := (j:ℝ)*log 2
  have he := below_est ha ht
  have hp := zero_lt_one.trans_le ht'
  have hs := scale_pos ha
  have hb : 0 ≤ threshold (Nat.log 2 j) A q := by
    have h₀ := poly_pos (Nat.log 2 j)
    unfold threshold
    positivity
  have h₁ : exp (a*t*w) ≤ exp (u*w)*exp (log 2*w) := by
    rw [← exp_add,exp_le_exp,← add_mul]
    exact mul_le_mul_of_nonneg_right he.2.1 hw
  apply le_trans _ (hr he.1)
  apply le_trans _ ((lt_div_iff₀ (exp_pos _)).mp hj).le
  rw [div_le_iff₀ (by positivity),pow_succ]
  apply le_trans (mul_le_mul h₁ (threshold_est ha ht ht' hl hq A) (by positivity) (by positivity))
  change exp (u*w) * exp (log 2*w) *
    (C*(log t)^A*threshold (Nat.log 2 j) A q) ≤
    threshold (Nat.log 2 j) A q * exp (u*w) * ((log t)^A*log t)
  linarith only [mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ exp (u*w)*(log t)^A*threshold (Nat.log 2 j) A q)]

end BorderRank.Exceptional
