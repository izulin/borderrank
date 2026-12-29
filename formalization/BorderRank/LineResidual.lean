import BorderRank.ExceptionalSmall
import BorderRank.HeatMean
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
def rem (k : ℕ) (s : ℝ) (m X Y : Pt) :=
  G (s-span k) m Y-G s m X-∑ i : Bool, G1 i s m X * dx i X Y
def budget (k : ℕ) (s : ℝ) (m X : Pt) :=
  G s m X / s + poly k^40 * exp (-(1000*poly k))*G (2*s) m X

structure Remainder (k : ℕ) (μ : Law Position) (H : Arms) (x : Position) : Prop where
  path : ∀ {s : ℝ} {m Y : Pt}, smooth k ≤ s → ‖Y-atPoint H x‖ ≤ poly k*span k →
    |rem k s m (atPoint H x) Y| ≤ poly k^90*budget k s m (atPoint H x)
  mean : ∀ {s : ℝ} {m : Pt}, smooth k ≤ s →
    |μ.expect (fun y => rem k s m (atPoint H x) (atPoint H y))| ≤
      100*poly k^14*budget k s m (atPoint H x)

def rest (k : ℕ) (u : Mix ℕ) (X Y : Pt) :=
  u.raw (smooth k-span k) Y/u.raw (smooth k) X - 1 -
    ∑ i : Bool, Gauss.X i (velocity u k X) * dx i X Y

def Combined : Prop :=
  ∀ {k : ℕ} {H : Arms} {μ : Law Position} {x : Position} {u : Mix ℕ} {s : ℝ},
    Large k → Active k u → smooth k ≤ s → s ≤ M k → Remainder k μ H x →
    (∀ Y, ‖Y-atPoint H x‖ ≤ poly k*span k →
      |rest k u (atPoint H x) Y| ≤ poly k^90*(ratio u k (atPoint H x)+1/s)) ∧
    |μ.expect (fun y => rest k u (atPoint H x) (atPoint H y))| ≤
      100*poly k^14*(ratio u k (atPoint H x)+1/s)

end BorderRank.Exceptional.Line
