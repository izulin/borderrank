import BorderRank.BridgeSpectrum
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Arms

/-! The contact tripod evaluated at its three tips. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Bridge
open OAI.LinearAlgebra.MatrixExponent Real Rectangle Rectangle.Minimum
variable {K : Type} [Field K]

theorem price_formula {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Rectangle.dStar x y z = Tripod.G x y z := by
  unfold Rectangle.dStar Tripod.G Tripod.harmonic
  field_simp
  ring

theorem of_atlas (A : Prices.Atlas K Twig) (h : Tripod.Arms)
    (price : ∀ v, Positive v → Twig.label A v = Rectangle.dStar (v 0) (v 1) (v 2)) :
    ∃ s : Spectrum K, Wires h s ∧
      ∀ T, logb 2 (max 1 (s.f T)) = A.price (Twig.mark (marks h)) (tensor T) := by
  obtain ⟨D,hD⟩ := A.valid (Twig.mark (marks h))
  have hp : Positive (marks h) := marks_pos h
  apply of_ordinary h _ hD
  · exact (price _ hp).trans ((price_formula h.Xpos h.Ypos h.Zpos).trans h.unit)
  all_goals
    rw [A.wire,Twig.mark_dist hp hp,ite_eq_right (by decide)]
    rfl

end BorderRank.Bridge
