import BorderRank.ExceptionalEntropy
import BorderRank.ExceptionalAxesEstimates

/-! # The one-phase Gaussian comparison in normalized coordinates -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {I : Type}

def smooth (k : ℕ) := poly k ^ 6400
def floor (k : ℕ) := exp (-(20*poly k))
def dust (k : ℕ) := exp (-(100*poly k))
def velocity (u : Mix I) (k : ℕ) (x : Pt) : Pt :=
  (u.speed (smooth k) true x,u.speed (smooth k) false x)
def ratio (u : Mix I) (k : ℕ) (x : Pt) :=
  u.rate (smooth k) x/u.raw (smooth k) x

structure Active (k : ℕ) (u : Mix I) : Prop where
  size : (u.S.card:ℝ) ≤ M k^6
  time : ∀ i ∈ u.S, smooth k ≤ u.τ i
  amp : u.B = norming^2
  base : u.e = floor k

/-- The denominator uses every current center, before deletion.
Losing a missed center is handled separately. -/
def Drift : Prop :=
  ∀ {k : ℕ} {H : Arms} {γ : ℝ} {x : Position} {μ : Steering.Law Position}
    {u : Mix ℕ} {s : ℝ}, Large k → Active k u → smooth k ≤ s → s ≤ M k → (∀ i ∈ u.S, u.τ i ≤ M k) →
    Estimates k H γ (velocity u k (atPoint H x)) x μ →
    ∀ z : Pt, μ.expect (fun y =>
      G (s-span k) (atPoint H y) z *
        (u.raw (smooth k) (atPoint H x)/u.raw (smooth k-span k) (atPoint H y))) ≤
      G s (atPoint H x) z * (1 + span k/poly k^6*(ratio u k (atPoint H x)+1/s)) +
      dust k * G (2*s) (atPoint H x) z

end BorderRank.Exceptional.Line
