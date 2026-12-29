import BorderRank.FlowCut
import BorderRank.FlowDist
import BorderRank.HeatMean
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat.Scale Steering GoodPath
open Heat (Scale Jet Kick)
open Shape (Direction)
variable {s : Scale} {d : Data} {k h α C a v : ℝ} {l : Calendar}
  {g : Direction} {x y : Position} {μ : Law Position}

def tick (g : Direction) (x : Position) := ⌊depth g.z x⌋₊
def period (g : Direction) (x y : Position) : ℝ := (tick g y:ℝ)-tick g x

theorem clockErr (p : 0 ≤ depth g.z x) (q : depth g.z x ≤ depth g.z y) :
    |period g x y-(depth g.z y-depth g.z x)| ≤ 1 := by
  unfold period tick
  rw [abs_le]
  constructor <;> linarith only [Nat.floor_le p,Nat.floor_le (p.trans q),
    Nat.lt_floor_add_one (depth g.z x),Nat.lt_floor_add_one (depth g.z y)]

theorem clockMean (p : 0 ≤ depth g.z x) (q : μ.All (fun y => depth g.z x ≤ depth g.z y))
    (r : |μ.expect (Rect.stepPrice g.z h x)| ≤ 1) :
    s.O 1 (μ.expect (period g x)-h) := by
  have m : ∀ y : Position, period g x y-(Rect.stepPrice g.z h x y+h) =
      period g x y-(depth g.z y-depth g.z x) := by
    intro y; simp [Rect.stepPrice,depth,dot];ring
  have t : |μ.expect (fun y => period g x y-(Rect.stepPrice g.z h x y+h))| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [← μ.expect_const (-1)]
      exact Law.mono_on q fun y hy => (m y).symm ▸ (abs_le.mp (clockErr p hy)).1
    rw [← μ.expect_const 1]
    exact Law.mono_on q fun y hy => (m y).symm ▸ (abs_le.mp (clockErr p hy)).2
  simp only [Law.expect_sub,Law.expect_add,Law.expect_const] at t
  exact B.scalar _ (by rw [abs_le];constructor <;> linarith [abs_le.mp r,abs_le.mp t])

theorem offset_eq (g : Direction) (α : ℝ) (x y : Position) :
    offset g.z α y = offset g.z α x + stepShape g.z x y := by
  unfold offset stepShape;abel

theorem radius_eq (z u v : Triple) :
    dist z (u+v) = dist z u + (shiftR z u v+dist z v) := by
  simp only [dist,shiftR,met,Pi.add_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intros;ring

theorem angle_eq (z u v : Triple) :
    skew z (u+v) = skew z u + (shiftA z u v+skew z v) := by
  have h := radius_eq z u v
  unfold dist shiftR at h
  simp only [skew,an,shiftA,h,dot,Pi.mul_apply,Pi.add_apply]
  ring
theorem both {P Q : Position → Prop} (u : μ.All P) (v : μ.All Q) :
    μ.All (fun x => P x ∧ Q x) := by
  induction μ with
  | pure _ => exact ⟨u,v⟩
  | split _ _ _ _ _ l r => exact ⟨l u.1 v.1,r u.2 v.2⟩

end BorderRank.Tripod.Capped.Rect.HeatFlow
