import BorderRank.TripodThreshold

/-! A general consequence of ATG for local linear maps at two sites
per arm. A shared name can be copied along the arm up to either site.
All ordinary inputs are independent labels, supplied to their three
sites at the prescribed distances. -/

set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Moving
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {J R : ℕ} {S V : Type}

/-- A local map factors through an intermediate alphabet M. The two
local matrices must ignore all inputs assigned to the other site. If
the outer site is outside the reach of the name, its matrix is fixed. -/
def Local (M : Type) [Fintype M] (inside : S → Bool) (reaches : Bool)
    (F : Fin J → (S → Fin R) → V → K) : Prop :=
  ∃ (inner : Fin J → (S → Fin R) → M → K)
    (outer : Fin J → (S → Fin R) → M → V → K),
    (∀ j x y, (∀ t, inside t = true → x t = y t) → inner j x = inner j y) ∧
    (∀ j k x y, (reaches = true → j = k) →
      (∀ t, inside t = false → x t = y t) → outer j x = outer k y) ∧
    ∀ j x v, F j x v = ∑ m, inner j x m * outer j x m v

def distance (a : ℝ) (near : Bool) := if near then a else 1

def send (M : Type) [Fintype M] (g a : ℝ) (full : Bool) (J : ℕ) :=
  (1-a)*g*log (Fintype.card M) + (if full then 1 else a)*g*log J

/-- ATG input. Apply the price formula to each independent shared
index, send the common name from the center to the requested sites
on the three arms, and deliver the messages to the tips. The contraction
is a sum over the name and over the arbitrary tuple of label values. -/
def Control (s : Contact K h) : Prop :=
  ∀ {I : Format} {J R : ℕ} {S : Type} [Fintype S] [DecidableEq S] (MX MY MZ : Type)
    [Fintype MX] [Fintype MY] [Fintype MZ] (x y z : S → Bool) (a b c : ℝ)
    (u v w : Bool) (X : Fin J → (S → Fin R) → I.X → K)
    (Y : Fin J → (S → Fin R) → I.Y → K) (Z : Fin J → (S → Fin R) → I.Z → K),
    0 < J → 0 < R → 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 0 < c → c ≤ 1 →
    Local MX x u X → Local MY y v Y → Local MZ z w Z →
    s.f ⟨I,fun i j k => ∑ q, ∑ t, X q t i * Y q t j * Z q t k⟩ ≤
      exp ((∑ t, G (h.X*distance a (x t)) (h.Y*distance b (y t)) (h.Z*distance c (z t))) *
        log R + send MX h.X a u J + send MY h.Y b v J + send MZ h.Z c w J)

end BorderRank.Tripod.Moving
