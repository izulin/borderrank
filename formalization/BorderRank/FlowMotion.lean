import BorderRank.FlowPolicy
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale Steering GoodPath
def shiftR (z y X : Triple) := 2*met z y X
def shiftA (z y X : Triple) := 2*an z y X
def mark (z y X : Triple) (V a b : ℝ) := V+a*shiftR z y X+b*shiftA z y X

structure Motion (s : Scale) (μ : Law Position) (g : Shape.Direction) (x : Position)
    (y : Triple) (k h a b : ℝ) : Prop where
  path : μ.All (fun z =>
    let X := Rect.stepShape g.z x z
    s.O 3960 (shiftR g.z y X) ∧ s.O 3960 (shiftA g.z y X) ∧
    s.O 1520 (dist g.z X) ∧ s.O 1520 (skew g.z X) ∧
    s.O 759 (depth g.z z-depth g.z x))
  radial : s.O 410 (μ.expect (fun z => dist g.z (Rect.stepShape g.z x z)) - h)
  angle : s.O 410 (μ.expect (fun z => skew g.z (Rect.stepShape g.z x z)))
  sq : s.O 6795 (μ.expect (fun z => shiftR g.z y (Rect.stepShape g.z x z) ^ 2) -
    2*h*dist g.z y)
  cross : s.O 6795 (μ.expect (fun z => shiftR g.z y (Rect.stepShape g.z x z) *
      shiftA g.z y (Rect.stepShape g.z x z)) - 2*h*skew g.z y)
  time : |μ.expect (Rect.stepPrice g.z h x)| ≤ 1
  work :
    let J z := mark g.z y (Rect.stepShape g.z x z) (Rect.stepPrice g.z h x z) a b
    h*(-k^2*(dist g.z y/2+skew g.z y)-2*k*(a*dist g.z y+b*skew g.z y)) +
      (1/10^10)*μ.expect (fun z => J z^2) ≤ μ.expect J + s.p 610*k

def Control : Prop :=
  ∀ (s : Scale) (g : Shape.Direction) (y : Triple) (k h a b : ℝ),
    1 ≤ s.q*g.c → total y = 0 → dist g.z y ≤ s.p 6400 → 0 ≤ k →
    s.O (-6399) k → s.p 740 ≤ h → h ≤ s.p 750 →
    s.B k 80 a → s.B k 80 b →
    ∃ d : Triple, total d = 0 ∧ ‖d‖ ≤ g.c ∧
      ∀ (x : Position) (ε : ℝ) (μ : Law Position), 0 ≤ ε → ε ≤ k →
      Rect.Estimates g.z (phaseK g.c) h ε d x μ → Motion s μ g x y k h a b
end BorderRank.Tripod.Capped.Rect.HeatFlow
