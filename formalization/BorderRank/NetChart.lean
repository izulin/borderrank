import BorderRank.BridgeTensor
import OAI.LinearAlgebra.MatrixExponent.Spectral.Place
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
/-- Coordinates of a finite array and the site of each coordinate. -/
structure Chart (P α : Type) where
  I : Type
  [has : Nonempty I]
  [site : Fintype I]
  leg : I → Type
  [dim : ∀ i, Fintype (leg i)]
  pos : I → P
  read : α ≃ ∀ i, leg i

attribute [instance] Chart.site Chart.dim Chart.has

namespace Chart
variable (A : Chart P α) (D : Chart P β)
def sees (p : P) (x y : α) := ∀ i, A.pos i = p → A.read x i = A.read y i
def repr (f : α → K) : Spectral.Raw K A.I :=
  Spectral.Raw.ofTable A.leg (fun x => f (A.read.symm x))
theorem coeff (f : α → K) (x : α) : (A.repr f).coeff (A.read x) = f x := by
  unfold repr; rw [Spectral.Raw.coeff_ofTable,A.read.symm_apply_apply]

def one (p : P) (α : Type) [Fintype α] : Chart P α where
  I := Unit
  leg _ := α
  pos _ := p
  read := ⟨fun a _ => a,fun f => f (),fun _ => rfl,fun _ => rfl⟩

def join : Chart P (α × β) where
  I := A.I ⊕ D.I
  leg := Sum.elim A.leg D.leg
  dim := Sum.rec (fun i => A.dim i) (fun i => D.dim i)
  pos := Sum.elim A.pos D.pos
  read := (A.read.prodCongr D.read).trans
    (Equiv.sumPiEquivProdPi (Sum.elim A.leg D.leg)).symm

theorem visible {p : P} {x y : α × β} :
    (A.join D).sees p x y ↔ A.sees p x.1 y.1 ∧ D.sees p x.2 y.2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,?_⟩
  rintro ⟨f,g⟩ (i|i)
  · exact f i
  · exact g i

def gather (l : A.I → S) : α ≃ (∀ s, (t : {i // l i = s}) → A.leg t.val) where
  toFun x _ i := A.read x i.val
  invFun y := A.read.symm (fun i => y (l i) ⟨i,rfl⟩)
  left_inv x := A.read.symm_apply_apply x
  right_inv f := by
    funext s i
    dsimp only
    rw [Equiv.apply_symm_apply]
    rcases i with ⟨i,rfl⟩
    rfl

theorem localize (l : A.I → S) (v : S → P) (hv : v ∘ l = A.pos)
    (iv : Function.Injective v) {s : S} {x y : α} :
    A.gather l x s = A.gather l y s ↔ A.sees (v s) x y := by
  constructor
  · intro e i hi
    rw [← hv] at hi
    exact congrFun e ⟨i,iv hi⟩
  · intro e
    funext i
    exact e _ ((congrFun hv _).symm.trans (congrArg v i.property))

theorem table [Fintype S] [DecidableEq S] (l : A.I → S) (f : α → K) (x : α) :
    ((A.repr f).group l).coeff (A.gather l x) = f x := by
  exact (Spectral.Raw.coeff_group l (A.repr f) (A.gather l x)).trans <| A.coeff f x
end Chart
end BorderRank.Net
