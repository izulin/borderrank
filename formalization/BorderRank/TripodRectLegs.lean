import BorderRank.ExceptionalSharing
import BorderRank.ExceptionalContact
import BorderRank.TripodRectGame
import BorderRank.TripodTarget
import BorderRank.TripodRectPhase

/-! Exact log leg sizes and weighted slack on the rectangular ray. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def rayAt (g : Direction) (w : ℝ) (i : ℕ) := (w*i) • side g.z

def fee (K : Type u) [Field K] (g : Direction) (w : ℝ) (i : ℕ) :=
  (br (Stop.product K (rayAt g w i)) : ℝ) / exp (w*i)

def dimRate (h : Arms) (i : Leg) := 1 - Walk.rho h i ^ 2

theorem dimRate_pos (h : Arms) (i : Leg) : 0 < dimRate h i :=
  sub_pos.mpr (pow_lt_one₀ (Walk.rho_pos h i).le (Walk.rho_lt h i) (by decide))

theorem dimRate_upper (h : Arms) (i : Leg) : dimRate h i ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

theorem ray_legs (e : g.z = Walk.z h) (t : ℝ) (i : Leg) :
    Stop.legs (t • side g.z) i = dimRate h i*t := by
  rw [e]
  have u := h.sum
  rcases Walk.leg_cases i with rfl|rfl|rfl <;>
    norm_num [Stop.legs,side,Walk.z,Walk.rho,dimRate,Fin.reduceAdd] <;>
    first | linear_combination -t*(1-h.t)*u | linear_combination -t*(1-h.u)*u |
      linear_combination -t*(1-h.v)*u

theorem ray_price (e : g.z = Walk.z h) (t : ℝ) :
    Stop.rate h (t • side g.z) = t := by
  have u := h.center
  unfold score at u
  unfold Stop.rate Walk.price
  simp only [ray_legs e]
  norm_num [dimRate,Walk.rho]
  linear_combination t*u

theorem fee_ge (s : Contact K h) (e : g.z = Walk.z h) (w : ℝ) (i : ℕ) :
    1 ≤ fee K g w i := by
  rw [fee,one_le_div (exp_pos _)]
  have u := Stop.lower s (rayAt g w i)
  rw [rayAt,ray_price e] at u
  exact u

theorem gain_legs (e : g.z = Walk.z h) {v : Triple} (hv : total v = 0) (i : Leg) :
    Stop.legs (Steering.gain g.z v) i = 2*Walk.rho h i*v i := by
  rw [e]
  have u := h.sum
  unfold total at hv
  rcases Walk.leg_cases i with rfl|rfl|rfl <;>
    norm_num [Stop.legs,Steering.gain,Walk.z,Walk.rho,Fin.reduceAdd] <;>
    first | linear_combination (1-h.t)*hv - v 0*u | linear_combination (1-h.u)*hv - v 1*u |
      linear_combination (1-h.v)*hv - v 2*u

theorem leg_exact (e : g.z = Walk.z h) (x : Position) (i : Leg) :
    Stop.legs x.gain i = dimRate h i * depth g.z x +
      2*Walk.rho h i*(coordinate g.z x i + g.z i - Move.unit x.out i) := by
  let v := coordinate g.z x + g.z - Move.unit x.out
  have hv : total v = 0 := by
    unfold v
    rw [total_sub,total_add,total_coordinate g.positive g.normalized,g.normalized,
      total_unit]
    norm_num
  have a : x.gain - depth g.z x • side g.z = Steering.gain g.z v := g.projection x
  have b : Stop.legs (x.gain - depth g.z x • side g.z) i =
      Stop.legs x.gain i - Stop.legs (depth g.z x • side g.z) i := by
    rcases Walk.leg_cases i with rfl|rfl|rfl <;> norm_num [Stop.legs] <;> ring
  rw [a,gain_legs e hv,ray_legs e] at b
  exact (sub_eq_iff_eq_add'.mp b.symm)

theorem price_exact (e : g.z = Walk.z h) (x : Position) :
    Stop.rate h x.gain = depth g.z x := by
  let v := coordinate g.z x + g.z - Move.unit x.out
  have hv : total v = 0 := by
    unfold v
    rw [total_sub,total_add,total_coordinate g.positive g.normalized,g.normalized,
      total_unit]
    norm_num
  have u := ray_price e (depth g.z x)
  unfold Stop.rate Walk.price at u ⊢
  simp only [leg_exact e,ray_legs e] at u ⊢
  norm_num [Walk.rho]
  unfold total v at hv
  simp only [Pi.add_apply,Pi.sub_apply] at hv
  linear_combination u + 2*h.A*hv + 2*(coordinate g.z x 0 + g.z 0 - Move.unit x.out 0)*h.tX +
    2*(coordinate g.z x 1 + g.z 1 - Move.unit x.out 1)*h.uY +
    2*(coordinate g.z x 2 + g.z 2 - Move.unit x.out 2)*h.vZ

end BorderRank.Tripod.Capped.Rect
