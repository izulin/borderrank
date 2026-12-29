import BorderRank.NetWires
import BorderRank.NetSource
import BorderRank.NetClose
import BorderRank.NetCompose
import BorderRank.NetCoalesce
import BorderRank.NetProducts
import BorderRank.NetConvex
import BorderRank.NetSumBound
import BorderRank.AvailableClosure

/-! Recover all placement and delivery inequalities from the spectral prices on the tripod. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
open Rectangle Rectangle.Minimum Tripod Real
variable {a : Prices.Atlas K Twig}
open Tripod.Cycle

def fromPrices (h : Arms) (hom : Twig.Homogeneous a) (law : PriceLaw a)
    (s : Spectrum K)
    (match' : ∀ T, logb 2 (max 1 (s.f T)) = a.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T)) :
    RawAtlas s h where
  price := fun {_} _ _ {d} D x y => (bundle h d D.I x y).cost a (array D)
  source := fun {_} X {_} f => Net.source h a hom s match' X f
  products := Net.products h a
  close := fun D x hx => Net.close h a s match' D x (cost_names h law hom _ x hx)
  compose := Net.compose h a
  wires := fun {_} _ _ l p {I} i j k => Net.wires h law l p (I:=I) i j k
  convex := fun D => Net.convex h a D
  coalesce := Net.coalesce h a hom s match'
  sum := fun D => Net.sum_bound h a D

theorem atContacts (hom : Twig.Homogeneous a) (law : PriceLaw a) : AtContacts K := by
  intro h
  obtain ⟨s,w,match'⟩ := Bridge.of_atlas a h law
  let A := fromPrices h hom law s match'
  exact ⟨A.contact w,⟨A.atlas w⟩,control a (A.contact w) match' (cost_label h law)⟩

end BorderRank.Net
