import BorderRank.TrackingCoordinates
import BorderRank.TrackingWindow

/-! The contact parameters and the drift coordinates for the moving
family, with the short side at index zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape Tripod.Sharing
variable {γ K : ℝ}

def direction (p : 1/2 < γ) (q : γ ≤ 1) : Direction where
  z i := (if i=0 then 1 else γ) / (1+2*γ)
  c := 1/12
  pos := by norm_num
  lower i := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + 2 * γ)]
    split <;> linarith
  upper i := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + 2 * γ)]
    split <;> linarith
  total := by
    have h : 0 < 1+2*γ := by linarith
    norm_num [Fin.sum_univ_three]
    field_simp
    ring

variable (p : 1/2 < γ) (q : γ ≤ 1)

theorem short_price : prices (direction p q).z 0 = 1-1/(4*γ^2) := by
  have hp : 0 < γ := by linarith
  norm_num [direction,prices,side,Fin.reduceAdd]
  field_simp
  ring

theorem long_price :
    prices (direction p q).z 1 = 1/2+1/(4*γ) ∧
    prices (direction p q).z 2 = 1/2+1/(4*γ) := by
  have hp : 0 < γ := by linarith
  norm_num [direction,prices,side,Fin.reduceAdd]
  constructor <;> field_simp <;> ring

theorem discount (hk : 0 < K) (h : γ-1/2 ≤ 1/K) :
    0 ≤ prices (direction p q).z 0 ∧ prices (direction p q).z 0*K ≤ 4 := by
  refine ⟨(direction p q).price_nonneg _,?_⟩
  rw [short_price]
  have t : 1-1/(4*γ^2) ≤ 4*(γ-1/2) := by
    have eq : 1-1/(4*γ^2) = (γ-1/2) * ((γ+1/2)/γ^2) := by
      have hp : 0 < γ := by linarith
      field_simp
      ring
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by nlinarith [sq_nonneg (γ-1/2)])) (by linarith)
  linarith only [mul_le_mul_of_nonneg_right t hk.le,(le_div_iff₀ hk).mp h]

theorem orientation (y : Triple) :
    imbalance (direction p q) y = (y 2-y 1)*(1+2*γ)/4 ∧
    offset (direction p q) y = y 0-γ*((y 1+y 2)/2) := by
  have hp : 0 < γ := by linarith
  have se : side (direction p q).z 1 = side (direction p q).z 2 := by
    norm_num [side,Fin.reduceAdd,direction]
    ring
  have e : side (direction p q).z 0 = γ*side (direction p q).z 2 := by
    norm_num [side,Fin.reduceAdd,direction]
    ring
  have ha : axis (direction p q) 0 = 0 := by
    rw [(axis_eq _).1]
    norm_num [direction]
  have l := side_pos (direction p q) 2
  constructor
  · rw [imbalance,longRate,se]
    change (_ * ((_+_) / (_ + _)) - _) / (2*(1/(1+2*γ))) = _
    field_simp
    ring
  rw [offset,ha,mul_zero,sub_zero,e,longRate,se]
  field_simp
  ring

theorem direction_price (y : Triple) :
    dot (prices (direction p q).z) y = (1-1/(4*γ^2))*y 0 +
      (1/2+1/(4*γ))*(y 1+y 2) := by
  rw [dot,short_price,(long_price p q).1,(long_price p q).2]
  ring

end BorderRank.Tracking
