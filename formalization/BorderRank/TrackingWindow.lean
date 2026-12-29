import BorderRank.TrackingAverage
import BorderRank.TripodWidth

/-! Localization of the moving shape. On a window of K√M indices the
tangent price approximates all the rounded products simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Tripod Tripod.Sharing
universe u

def spread (α : ℝ) (M : ℕ) : ℝ := (M:ℝ)^(1-α)
def span (α : ℝ) (M : ℕ) : ℕ := ⌊spread α M * √M⌋₊

structure Block (α : ℝ) (M : ℕ) : Prop where
  large : 1 ≤ M
  lower : 1/2 < α
  upper : α < 1
  logarithm : log M ≤ spread α M
  wide : 2 ≤ spread α M

theorem blocks {α : ℝ} (ha : 1/2 < α) (hb : α < 1) :
    ∀ᶠ M : ℕ in atTop, Block α M := by
  filter_upwards [eventually_ge_atTop 1,Density.loss_eventually_le_rpow 2 (sub_pos.mpr hb)]
    with M hp h
  refine ⟨hp,ha,hb,?_,(le_max_left _ _).trans h⟩
  exact (show log M ≤ Density.loss M by unfold Density.loss;linarith).trans
    ((le_max_right _ _).trans h)

variable {α : ℝ} {M J j : ℕ} (p : Block α M)

namespace Block
include p

theorem spread_pos : 0 < spread α M := by linarith [p.wide]

theorem spread_le : spread α M ≤ √M := by
  rw [spread,sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.large) (by linarith [p.lower])

theorem span_pos : 1 ≤ span α M := Nat.le_floor (by
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (by linarith [p.wide])
    (one_le_sqrt.mpr (by exact_mod_cast p.large)))

theorem span_le : span α M ≤ M := by
  have r := p.spread_pos
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Nat.floor_le (by positivity : 0 ≤ spread α M * √M)).trans
  simpa [← sq] using (mul_le_mul_of_nonneg_right p.spread_le (sqrt_nonneg _)).trans_eq
    (by rw [← sq,sq_sqrt (Nat.cast_nonneg M)] : √(M:ℝ)*√M = M)

theorem reciprocal (h : M ≤ J) (hJ : J ≤ 2*M) :
    1 / (2*spread α M) ≤ beta α J - 1/2 ∧ beta α J - 1/2 ≤ 1 / spread α M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast p.large
  have hj : (M:ℝ) ≤ J := by exact_mod_cast h
  have hi : (J:ℝ) ≤ 2*M := by exact_mod_cast hJ
  have pi := hm.trans_le hj
  have hl : spread α M ≤ (J:ℝ)^(1-α) := rpow_le_rpow hm.le hj (sub_nonneg.mpr p.upper.le)
  have ht : (J:ℝ)^(1-α) ≤ 2*spread α M := by
    refine (rpow_le_rpow pi.le hi (sub_nonneg.mpr p.upper.le)).trans ?_
    rw [mul_rpow (by norm_num) hm.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith [p.lower] : 1-α ≤ 1)).trans (rpow_one _).le
  rw [show beta α J-1/2 = 1/(J:ℝ)^(1-α) by rw [beta,rpow_sub pi,rpow_one,one_div_div];ring]
  exact ⟨one_div_le_one_div_of_le (by positivity) ht,one_div_le_one_div_of_le p.spread_pos hl⟩

theorem at_most_one (h : M ≤ J) (hJ : J ≤ 2*M) : beta α J ≤ 1 := by
  linarith [(p.reciprocal h hJ).2, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) p.wide]

theorem near (h : M ≤ J) (hJ : J ≤ 2*M) (hl : J ≤ j) (hu : j < J + span α M) :
    |beta α j - beta α J| ≤ 1/√(log ((2:ℝ)^j)) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast p.large
  have t : (M:ℝ) ≤ J := by exact_mod_cast h
  have e : (J:ℝ) ≤ j := by exact_mod_cast hl
  have pJ := pm.trans_le t
  have pj := pJ.trans_le e
  have pk := p.spread_pos
  have h₁ : beta α j ≤ beta α J := by
    rw [beta,beta,← rpow_sub_one pj.ne',← rpow_sub_one pJ.ne']
    exact add_le_add_right (rpow_le_rpow_of_nonpos pJ e (sub_nonpos.mpr p.upper.le)) _
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub]
  have d : (j:ℝ)-J ≤ spread α M * √M := by
    have z : (j:ℝ) < J + (span α M:ℝ) := by exact_mod_cast hu
    exact (show (j:ℝ) - J ≤ span α M by linarith).trans (Nat.floor_le (by positivity))
  have h₂ : (beta α J - beta α j)*j ≤ √(j:ℝ) := by
    have e₁ := mul_le_mul_of_nonneg_left (p.reciprocal h hJ).2 (sub_nonneg.mpr e)
    have e₂ := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 1/spread α M)
    rw [show 1/spread α M*(spread α M*√M) = √M by field_simp] at e₂
    have e₃ : (beta α J-1/2)*J ≤ (beta α j-1/2)*j := by
      rw [beta,beta,add_sub_cancel_left,add_sub_cancel_left,div_mul_cancel₀ _ pJ.ne',
        div_mul_cancel₀ _ pj.ne']
      exact rpow_le_rpow pJ.le e (by linarith [p.lower])
    linarith only [sqrt_le_sqrt (t.trans e), e₁,e₂,e₃]
  rw [log_pow]
  apply le_trans _ (one_div_le_one_div_of_le
    (sqrt_pos.mpr (mul_pos pj (log_pos (by norm_num : (1:ℝ)<2))))
    (sqrt_le_sqrt (mul_le_of_le_one_right pj.le Steering.Clock.logtwo.2)))
  rw [le_div_iff₀ (sqrt_pos.mpr pj)]
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr pj)
  rwa [mul_assoc,← sq,sq_sqrt pj.le,one_mul]

end Block
end BorderRank.Tracking
