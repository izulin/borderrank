import BorderRank.OAIPrices
import BorderRank.OAIExistence

/-! # Homogeneous tripods over every small field, including the rationals -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent
open MatrixExponent.Rectangle MatrixExponent.Rectangle.Minimum
open Filter Topology
open scoped Classical
namespace BorderRank.OAI

theorem all_fields (F : Type) [Field F] :
    ∃ A : MatrixExponent.Prices.Atlas F Twig, Twig.Homogeneous A ∧
      ∀ v : Vec, Positive v → Twig.label A v = dStar (v 0) (v 1) (v 2) := by
  let P : Tower F := ⟨residue⟩
  have each (n : Finset F) :
      ∃ A : MatrixExponent.Prices.Atlas (P.K n) Twig, Twig.Homogeneous A ∧
        ∀ v : Vec, Positive v → Twig.label A v = dStar (v 0) (v 1) (v 2) :=
    positive (P.src n).K
  choose A hA hD using each
  refine ⟨P.atlas A,?_,?_⟩
  · intro S _ _ _ x s hs T
    apply tendsto_nhds_unique (P.tendsto_price A (Twig.dilate s ∘ x) T)
    apply (tendsto_const_nhds.mul (P.tendsto_price A x T)).congr'
    exact Eventually.of_forall fun n => (hA n x s hs _).symm
  intro v hv
  apply tendsto_nhds_unique (P.tendsto_price A (Twig.mark v) 2)
  apply tendsto_const_nhds.congr'
  filter_upwards [Tower.eventually (P.image_two (S:=Fin 3))] with n hn
  rw [hn]
  exact (hD n v hv).symm

theorem zero_char :
    ∃ A : MatrixExponent.Prices.Atlas ℚ Twig, Twig.Homogeneous A ∧
      ∀ v : Vec, Positive v → Twig.label A v = dStar (v 0) (v 1) (v 2) :=
  all_fields ℚ

end BorderRank.OAI
