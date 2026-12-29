import BorderRank.NetLabel
import BorderRank.NetThree
import OAI.LinearAlgebra.MatrixExponent.Prices.Chord
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
variable [PseudoMetricSpace P]
namespace Chart
variable (A : Chart P α)
def cost (a : Prices.Atlas K P) (f : α → K) :=
  a.price A.pos (Spectral.Tensor.ofRaw (A.repr f))

def rename (e : β ≃ α) : Chart P β where
  I := A.I
  leg := A.leg
  pos := A.pos
  read := e.trans A.read
theorem cost_rename (a : Prices.Atlas K P) (f : α → K) (e : β ≃ α) :
    (A.rename e).cost a (f ∘ e) = A.cost a f := by
  unfold cost
  change a.price A.pos (Spectral.Tensor.ofRaw (Spectral.Raw.ofTable A.leg
    (fun x => f (e (e.symm (A.read.symm x)))))) = _
  simp only [Equiv.apply_symm_apply]
  rfl

theorem group_cost [Fintype S] [DecidableEq S] [Nonempty S] (a : Prices.Atlas K P)
    (f : α → K) (i : S → P) (u : A.I → S) (hu : i ∘ u = A.pos) :
    A.cost a f = a.price i (Spectral.Tensor.ofRaw ((A.repr f).group u)) := by
  unfold cost
  rw [← hu, a.place,Function.comp_apply,Spectral.Tensor.place_ofRaw]
end Chart
end BorderRank.Net
