import BorderRank.ExceptionalAxes
import BorderRank.TripodRectPhase

/-! # Interface for the two normalized axes of a one-parameter family -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss

def axes (z v : Triple) : Pt :=
  (v 0 / √(2*z 0*(1-z 0)), (v 1-v 2) / √(4*z 1))
def atPoint (H : Arms) (x : Position) : Pt :=
  axes (z H) (coordinate (z H) x - coordinate (z H) first)
def aimAt (H : Arms) (q w : Triple) : Pt :=
  axes (z H) (Stop.center H q w - coordinate (z H) first)
def direction (γ : ℝ) := 1/(2*γ)
def energy (a : ℝ) (v : Pt) := a*v.1^2 + (1-a)*v.2^2

structure Estimates (k : ℕ) (H : Arms) (γ : ℝ) (v : Pt) (x : Position)
    (μ : Steering.Law Position) : Prop where
  path : μ.All (fun y => ‖atPoint H y-atPoint H x‖ ≤ poly k*span k ∧
    |cash (z H) (span k) x y| ≤ poly k*span k)
  mean (i : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)) - span k*X i v| ≤
      poly k*(‖v‖+span k*‖v‖^2+eps k)
  cross (i j : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x) (atPoint H y)) -
      (if i=j then span k else 0)| ≤
      poly k*(√(span k)+span k^2*‖v‖+span k^2*eps k)
  price : |μ.expect (cash (z H) (span k) x) + span k/2*energy (direction γ) v| ≤
    poly k*(‖v‖^2+eps k)
  square : μ.expect (fun y => cash (z H) (span k) x y ^ 2) ≤
    100*span k*‖v‖^2 + poly k*(‖v‖^2+span k^2*‖v‖^4+eps k)

structure Implements {k a : ℕ} {R c U t γ : ℝ} {H : Arms}
    (w : Window k a R c U H (1,γ) t) : Prop where
  axis (β : ℝ) (j : ℕ) :
    (aimAt H (target (start k a (1,γ)) t) (logs (1,β) j)).2 = 0
  distance (q v : Triple) (x : Position) :
    (dx true (aimAt H q v) (atPoint H x))^2 + (dx false (aimAt H q v) (atPoint H x))^2 =
      2*radial (z H) (lag H q v x)
  run (m : Histogram w.patch.dir (Stop.slots k)) (j : ℕ) (v : Pt)
    (small : ‖v‖ ≤ 1/poly k) :
    ∃ as, Ready (m.lens (j+halvings k)) (m.lens j) as ∧
      ∀ x, Estimates k H γ v x (Move.run as x)

def AxisControl : Prop :=
  ∀ R c : ℝ, 0 < c → ∃ L : ℝ, ∀ {k a : ℕ} {U t γ : ℝ} {H : Arms},
    L ≤ poly k → ∀ w : Window k a R c U H (1,γ) t, Implements w

end BorderRank.Exceptional.Line
