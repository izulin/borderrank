import BorderRank.ThinNormalize
import GrowResult

/-! The threshold input to the steering construction follows from the
formalized estimate in Theorem 1.3 of the thin-matrix paper. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border
universe u

theorem threshold (c : ℝ) (hc : 0 < c) (h₁ : c ≤ 1) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c := by
  have h : 0 < c^2 := by positivity
  obtain ⟨C,_,bound⟩ := Grow.border_threshold.{u} h (by linarith : 2-c^2 < 2)
  exact uniform_error hc h₁ (Grow.error_tendsto C) bound

end BorderRank.Steering.Frame.Shape
