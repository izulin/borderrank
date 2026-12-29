import BorderRank.FlowDelete
import BorderRank.TripodRectPolicy
import BorderRank.TripodRectPhase
import BorderRank.HeatPoint
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale Steering GoodPath
def met (z x y : Triple) := ∑ i, x i*y i/(4*z i)
def an (z x y : Triple) := dot (arm z*x) y - met z x y/2
def dist (z x : Triple) := met z x x
def skew (z x : Triple) := an z x x

namespace Calendar
variable (l : Calendar)
def e (n : ℕ) (r : ℝ) :=
  ∑ i ∈ l.I, l.fee i*(coeff l.b*E l.b (l.T n i) r)
def value (n : ℕ) (r a : ℝ) :=
  log (l.M n r 0)/2 - (l.e n r + a*l.P n 0 n r)/l.M n r 0

def χ (x : ℝ) := if 1 ≤ x then 1-1/x else 0
def potential (z : Triple) (α C u : ℝ) (x : Position) :=
  let n := ⌊depth z x⌋₊
  let y := offset z α x
  χ ((C+depth z x-u+l.value n (dist z y) (skew z y))/10^20)

end Calendar

structure Region (s : Scale) (l : Calendar) (r : ℝ) (n : ℕ) : Prop where
  nn : l.I.Nonempty
  fee : ∀ i ∈ l.I, 0 < l.fee i
  minT : ∀ i ∈ l.I, 3*l.b ≤ 2*l.T n i
  window : ∀ i ∈ l.I, s.p 6399 ≤ l.T n i
  hot : ∀ i ∈ l.I, coeff l.b*decay (l.T n i)*exp (r/l.T n i/2) ≤ s.p 12
  endAt : ∀ i ∈ l.I, l.due i ≤ l.endAt
  approx : 1/(l.terms+1:ℝ) ≤ s.p (-8000)*l.M n r 1
  rad : l.b+r = s.p 6400
  low : 0 ≤ r

def Advance : Prop :=
  ∀ (s : Scale) (g : Shape.Direction) (l : Calendar) (x : Position) (α C u h : ℝ),
  let n := ⌊depth g.z x⌋₊
  let r := dist g.z (offset g.z α x)
  1 ≤ s.q*g.c → 0 ≤ depth g.z x → Region s l r n →
  s.p 740 ≤ h → h ≤ s.p 750 →
  0 < l.potential g.z α C u x →
  ∃ d : Triple, total d = 0 ∧ ‖d‖ ≤ g.c ∧
    ∀ (ε : ℝ) (μ : Law Position), 0 ≤ ε → (∀ i ∈ l.I, ε ≤ (l.T n i)⁻¹) →
      Rect.Estimates g.z (phaseK g.c) h ε d x μ →
      μ.All (fun z => depth g.z x ≤ depth g.z z) →
      ∀ F : Position → ℝ, (∀ z, 0 ≤ F z) →
        (∀ z, depth g.z x ≤ depth g.z z →
          depth g.z z - depth g.z x ≤ s.p 759 →
          |dist g.z (offset g.z α z)-r| ≤ s.p 4000 →
          l.potential g.z α C (u+h) z ≤ F z) →
        l.potential g.z α C u x ≤ μ.expect F
end BorderRank.Tripod.Capped.Rect.HeatFlow
