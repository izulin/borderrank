import BorderRank.NetOrder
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

variable [Fintype α] {f : α → K} {g : β → K} {k : β → α → K}

theorem Factors.cost (b : Factors A D k) (a : Prices.Atlas K P)
    (e : ∀ x, g x = ∑ y, k x y*f y) :
    D.cost a g ≤ A.cost a f := by
  let w := univ.image A.pos ∪ univ.image D.pos
  let i : w → P := Subtype.val
  let p : A.I → w := fun x => ⟨_,mem_union_left _ (mem_image_of_mem A.pos (mem_univ x))⟩
  let q : D.I → w := fun x => ⟨_,mem_union_right _ (mem_image_of_mem D.pos (mem_univ x))⟩
  let _ : Nonempty w := ⟨p (Classical.arbitrary _)⟩
  rw [A.group_cost a f i p rfl,D.group_cost a g i q rfl]
  refine Price.mono a i ((Spectral.Tensor.ofRaw_le ..).mpr ?_)
  obtain ⟨L,h⟩ := b.split i p q rfl rfl Subtype.val_injective
  apply (Spectral.Raw.restricts_iff ..).mpr
  refine ⟨L,?_⟩
  change ∀ x : (s : w) → (t : {j // q j = s}) → D.leg t.val, _
  intro x
  obtain ⟨x,rfl⟩ := (D.gather q).surjective x
  refine (D.table q g x).trans ((e x).trans ?_)
  refine Fintype.sum_equiv (A.gather p) _ _ ?_
  intro y
  exact congrArg₂ (· * ·) (h x y) (A.table p f y).symm
end BorderRank.Net
