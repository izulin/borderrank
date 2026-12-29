import BorderRank.Trade
import BorderRank.TripodSharing

/-! The finite steering problem for the capped square estimate.
This interface contains only integer sizes, two-branch probabilities
and real costs. No fields, tensors or polynomial maps occur in it. -/

set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Walk Density
variable {J M : ℕ}

/-- A polynomial split reduces the total size by r. The change-of-leg
probability equals r divided by the old total polynomial size. -/
def switch (p : ℕ) := 1/((p:ℝ)+2)

inductive Tree (J M : ℕ) (m : ℕ → ℕ) : Size → Size → Leg → Size → ℝ → Prop where
  | miss (a w : Size) (o : Leg) (b : Size) : Tree J M m a w o b 0
  | stop {a w : Size} {o : Leg} {b w' : Size} {i : ℕ} :
      i ∈ Ico J (J+M) → (∀ k, k ≠ o → m i ≤ a k) →
      Positive w' → w' ≤ w → (∀ k, 4^i*dim w' k ≤ b k) →
      Tree J M m a w o b (Walk.cost symmetric (dim w') * exp (rate*i) / Walk.cost symmetric b)
  | crop {a w a' w' : Size} {o : Leg} {b : Size} {v : ℝ} :
      (∀ k, k ≠ o → a' k ≤ a k) → w' ≤ w →
      Tree J M m a' w' o b v → Tree J M m a w o b v
  | weaken {a w : Size} {o : Leg} {b : Size} {v v' : ℝ} :
      v ≤ v' → Tree J M m a w o b v' → Tree J M m a w o b v
  | split {a w : Size} {i : Leg} {rev : Bool} {p r t : ℕ}
      {b x y : Size} {v u : ℝ} :
      a i = t+1 → (p+1)*r = a (ahead i rev) + a (ahead i (!rev)) + t →
      Part i (1-switch p) b x → Part i (switch p) b y →
      Tree J M m a (change w i ((p+2)*w i)) (ahead i (!rev)) x v →
      Tree J M m a w (ahead i rev) y u →
      Tree J M m (change a (ahead i rev) (a (ahead i rev)+r))
        (change w i ((p+1)*w i)) (ahead i (!rev)) b
        ((1-switch p)*v + switch p*u)

/-- A finite grid of targets. P is the common unnormalized price
relative to the initial wires. The last inequality records the size
of the initial polynomial in terms of the available probability. -/
structure Grid (C d : ℝ) (J M a : ℕ) (H : ℕ → ℝ) (m : ℕ → ℕ) where
  n : ℕ
  S : ℕ
  A : Size
  W : Size
  o : Leg
  B : Fin n → Size
  v : Fin n → ℝ
  P : ℝ
  Q : ℝ
  pn : 0 < n
  ps : 0 < S
  pp : 0 < P
  pw : Positive W
  pb : ∀ i, Positive (B i)
  length : A 0+A 1+A 2 ≤ S
  trees : ∀ i, Tree J M m A W o (B i) (v i)
  yield : ∀ i, P * Walk.cost symmetric (dim W) ≤ v i * Walk.cost symmetric (B i)
  excess : ∀ i, 2 * exp ((1+labelFactor)*d) * Walk.cost symmetric (B i) ≤
    Q * P * Walk.cost symmetric (dim W)
  growY : Sharing.Spaced Q (fun i => (B i 1:ℝ)^symmetric.Y)
  growZ : Sharing.Spaced Q (fun i => (B i 2:ℝ)^symmetric.Z)
  budget : (∑ i ∈ Ico J (J+M), 1 / H i^2) * S^2 ≤
    C * (n * (a:ℝ) * P)^2 * ray 1 d M

def Stopping (C : ℝ) : Prop :=
  ∀ (d : ℝ) (J M a : ℕ) (H : ℕ → ℝ) (m : ℕ → ℕ),
    1 ≤ d → 1 ≤ J → 1 ≤ M → 1 ≤ a →
    (∀ i ∈ Ico J (J+M), 1 ≤ H i) →
    (∀ i ∈ Ico J (J+M), (m i : ℝ) ≤ 2*a*exp (rate*i)*H i) →
    Nonempty (Grid C d J M a H m)

end BorderRank.Tripod.Capped
