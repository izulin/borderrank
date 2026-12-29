import BorderRank.RectUpper
import BorderRank.ThinThreshold
import BorderRank.ThresholdTail
import BorderRank.TripodGap

/-! Upper half of Theorem 4.2, including the exact thin-product
dependency. The constants do not depend on the coefficient field. -/
namespace BorderRank
open Real Steering
universe u
set_option autoImplicit false

theorem all_shapes_upper (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ a b c : ℕ, 0 < c → c ≤ a → c ≤ b → log a ≤ A*log b → log b ≤ A*log a →
        let P := exp (logPrice a b c)
        (br (mm F a b c):ℝ) ≤ C * P * (1+√(log (P/((a:ℝ)*b)))) :=
  rect_upper Frame.Shape.threshold A ha

end BorderRank
