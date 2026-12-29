import BorderRank.TrackingWindow
import BorderRank.TripodBatching

/-! The width grid has logarithmic spacing O(K + √log B). The
coefficient of the log-batch term uses the decay of the tripod arms. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Tripod Tripod.Sharing

def spacing := 1 + 16*(log 16 + 2*labelFactor)
def step (α : ℝ) (M B : ℕ) := spacing * (spread α M + √(log B))
theorem spacing_pos : 0 < spacing := by
  have hl : 0 < log 16 := log_pos (by norm_num)
  unfold spacing
  have := labelFactor_pos
  positivity

theorem grid_log {q : ℝ} (hq : 0 ≤ q) :
    q ≤ log (⌈exp q⌉₊:ℝ) ∧ log (⌈exp q⌉₊:ℝ) ≤ q + 1 := by
  have hl := Nat.le_ceil (exp q)
  have hp := one_le_exp_iff.mpr hq
  refine ⟨by simpa using log_le_log (exp_pos q) hl,?_⟩
  calc
    _ ≤ log (exp q * 2) := log_le_log ((exp_pos q).trans_le hl)
      (by linarith [Nat.ceil_lt_add_one (exp_pos q).le])
    _ ≤ _ := by
      rw [log_mul (exp_pos _).ne' (by norm_num),log_exp]
      linarith [Steering.Clock.logtwo.2]

namespace Block
variable {α : ℝ} {M J B : ℕ} (p : Block α M)
include p

theorem step_pos (B : ℕ) : 0 < step α M B :=
  mul_pos spacing_pos (add_pos_of_pos_of_nonneg p.spread_pos (sqrt_nonneg _))

theorem adjacent {γ : ℝ} (g : 1/2 < γ) (h : γ ≤ 1)
    (hl : 1/(2*spread α M) ≤ γ-1/2) (hu : γ-1/2 ≤ 1/spread α M) :
    let t := widthArms g
    1/(16*spread α M) ≤ (1-(t.Y+t.Z))*min t.Y t.Z ∧ t.A ≤ 1/spread α M := by
  have pg : 0 < γ := by linarith
  have pk := p.spread_pos
  have y := (widthArms g).Ypos
  have h₁ : 1/4 ≤ 1 - ((widthArms g).Y+(widthArms g).Z) := by
    rw [(width_rates g).2.1,sub_sub_cancel]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h₂ : 1/(4*spread α M) ≤ (widthArms g).Y := by
    refine le_trans (b := (γ-1/2)/2) ?_ ?_
    · field_simp at hl ⊢;linarith
    change _ ≤ (4*γ^2-1)/(8*γ^2)
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ 2*γ-1 by linarith)
      (show 0 ≤ 2*γ+1-2*γ^2 by nlinarith)]
  have h₃ : (widthArms g).Y ≤ 2*(γ-1/2) := by
    change (4*γ^2-1)/(8*γ^2) ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (2*γ-1)) (by positivity : 0 ≤ 4*γ+1)]
  have hu' : (widthArms g).u ≤ 1/2 := by
    have t := (widthArms g).sum
    rw [show (widthArms g).v = (widthArms g).u from rfl] at t
    linarith [(widthArms g).tpos]
  dsimp only
  rw [show (widthArms g).Z = (widthArms g).Y from rfl] at h₁ ⊢
  rw [min_self]
  constructor
  · rw [show 1 / (16 * spread α M) = 1/4 * (1/(4*spread α M)) by field_simp;norm_num]
    exact mul_le_mul h₁ h₂ (by positivity) (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hu' y.le,(widthArms g).uY,h₃,hu]

theorem charge (pb : 1 ≤ B) :
    √(log ((↑(span α M * B):ℝ))) ≤ spread α M + √(log B) := by
  have pk := p.spread_pos
  have ps := p.span_pos
  have hl := (log_le_log (by positivity) (Nat.cast_le.mpr p.span_le)).trans p.logarithm
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [sq_sqrt (log_natCast_nonneg B),p.wide,sqrt_nonneg (log B)]

theorem step_price (pb : 1 ≤ B) {γ : ℝ} (g : 1/2 < γ) (h : γ ≤ 1)
    (hl : 1/(2*spread α M) ≤ γ-1/2) (hu : γ-1/2 ≤ 1/spread α M) :
    let t := widthArms g
    log 16 + labelFactor*(1+t.A*√(log (↑(span α M * B):ℝ))) ≤
      1/(16*spread α M)*(step α M B - 1) := by
  have pk := p.spread_pos
  have hlp : 0 < log 16 := log_pos (by norm_num)
  have lfp := labelFactor_pos
  have u := (p.adjacent g h hl hu).2
  have t := mul_le_mul u (p.charge pb) (sqrt_nonneg _) (by positivity)
  dsimp only
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add_right t 1) lfp.le))
  unfold step spacing
  field_simp
  linarith only [p.wide, sqrt_nonneg (log B),
    mul_nonneg hlp.le (sqrt_nonneg (log B)), mul_nonneg lfp.le (sqrt_nonneg (log B))]

end Block
end BorderRank.Tracking
