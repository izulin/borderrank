import BorderRank.HeatWindow
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
def radius (y : Triple) := 3/4 * dot y y
def linear (y X : Triple) := 3/2 * dot y X

structure Moments (s : Scale) (μ : Law Position) (r k h : ℝ)
    (L c V : Position → ℝ) : Prop where
  path : μ.All (fun z => Kick s (L z) (c z) (h+V z))
  first : s.O 400 (μ.expect L + 2*h*k*r)
  second : s.O 400 (μ.expect c - h)
  square : s.O 6790 (μ.expect (fun z => L z ^ 2) - 2*h*r)
  price : s.B k 200 (μ.expect V + h*k^2*r/2)
  cancel : s.B k 200 (μ.expect (fun z => (V z - k*L z/2)^2))

def Radial : Prop := ∀ (s : Scale) (y : Triple) (k h ε : ℝ) (x : Position) (μ : Law Position),
  total y = 0 → radius y ≤ s.p 6400 → 0 ≤ k → s.O (-6300) k →
  s.p 740 ≤ h → h ≤ s.p 750 → 0 ≤ ε → ε ≤ k →
  Estimates phaseK h ε ((-k/2) • y) x μ →
  Moments s μ (radius y) k h (fun z => linear y (stepShape x z))
    (fun z => radius (stepShape x z)) (stepPrice h x)
end BorderRank.Tripod.Capped.Heat
