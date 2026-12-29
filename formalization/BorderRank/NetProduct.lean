import BorderRank.NetApply
import BorderRank.NetWire
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
variable [PseudoMetricSpace P] {a : Prices.Atlas K P} {A : Chart P α} {D : Chart P β}

def pair (f : α → K) (g : β → K) (x : α × β) := f x.1*g x.2
theorem cost_join (A : Chart P α) (D : Chart P β) (a : Prices.Atlas K P)
    (f : α → K) (g : β → K) :
    (A.join D).cost a (pair f g) ≤ A.cost a f + D.cost a g := by
  let v := Sum.elim A.pos D.pos
  let R := (A.repr f).group (Sum.inl : A.I → A.I ⊕ D.I)
  let T := (D.repr g).group (Sum.inr : D.I → A.I ⊕ D.I)
  have h : (R*T).Restricts ((A.join D).repr (pair f g)) := by
    let L (s : A.I ⊕ D.I) (x : Sum.elim A.leg D.leg s) :
        (R*T).leg s := (fun i => cast (congrArg (Sum.elim A.leg D.leg) i.property.symm) x,
        fun i => cast (congrArg (Sum.elim A.leg D.leg) i.property.symm) x)
    refine Spectral.Raw.Restricts.pullback L ?_
    change ∀ x : (i : A.I ⊕ D.I) → Sum.elim A.leg D.leg i, _
    intro x
    obtain ⟨x,rfl⟩ := (A.join D).read.surjective x
    refine ((A.join D).coeff _ x).trans (Eq.trans ?_ (Spectral.Raw.coeff_mul R T _).symm)
    unfold R T
    rw [Spectral.Raw.coeff_group,Spectral.Raw.coeff_group]
    exact congrArg₂ (· * ·) (A.coeff f x.1).symm (D.coeff g x.2).symm
  rw [A.group_cost a f v Sum.inl rfl,D.group_cost a g v Sum.inr rfl]
  let _ := Prices.Atlas.sum_nontrivial A.I D.I
  apply le_trans _ (Price.mul a v _ _)
  let _ : DecidableEq (A.join D).I := inferInstanceAs (DecidableEq (A.I ⊕ D.I))
  rw [cost_explicit]
  exact Price.mono a v ((Spectral.Tensor.ofRaw_le ..).mpr h)
end BorderRank.Net
