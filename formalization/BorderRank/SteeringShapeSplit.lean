import BorderRank.SteeringShapeStation

/-! Geometric and threshold estimates used in the final scale. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border GoodPath.Shape
universe u

def Split (X : Triple) (g : Direction) (n k : ℕ) (C L : ℝ) :=
  let s := (Clock.R k:ℝ)*log 2
  ∀ v : Triple, total v = 0 → (∀ i, |v i| ≤ C*√s) →
    ∃ y : Triple, (∀ i, 0 < y i) ∧ g.c^2*y 2 ≤ y 1 ∧ g.c^2*y 1 ≤ y 2 ∧
      y 0 ≤ y 1*y 2/(y 1+y 2) ∧ y 1+y 2 ≤ s-2200*log (Clock.R k)+L ∧
      ∀ i, X i ≤ y i + side g.z i*Phase.paid (n*log 2) s - gain g.z v i +
        (if i=1 then 2200*log (Clock.R k) else 0) + L

def Thin (F : Type u) [Field F] (Q c : ℝ) :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 ≤ z → c^2*y ≤ x → c^2*x ≤ y →
    z ≤ x*y/(x+y) → ∃ r : ℕ, (r:ℝ) ≤ Q*exp (x+y) ∧
      Ranked r (matrix F ⌈exp x⌉₊ ⌈exp y⌉₊ ⌈exp z⌉₊)

end BorderRank.Steering.Frame.Shape
