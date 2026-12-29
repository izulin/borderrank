import BorderRank.NetSelect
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


theorem cost_constant (D : Chart P β) (a : Prices.Atlas K P) (c : K) :
    D.cost a (fun _ => c) ≤ 0 := by
  let p := D.pos (Classical.arbitrary _)
  refine le_trans ?_ (cost_one a p (fun _ : Unit => c)).le
  exact pull (l:=fun _ => ()) (fun _ _ _ _ _ _ => rfl) (fun _ => rfl)

theorem cost_multiply [Fintype β] (D : Chart P β) (a : Prices.Atlas K P)
    (f g : β → K) : D.cost a (fun x => f x * g x) ≤ D.cost a f + D.cost a g := by
  refine le_trans ?_ (cost_join D D a f g)
  exact pull (l:=fun x => (x,x)) (fun _ _ _ e => (D.visible _).mpr ⟨e,e⟩) (fun _ => rfl)

theorem cost_prod [Fintype β] [Fintype S] (D : Chart P β) (a : Prices.Atlas K P)
    (f : S → β → K) : D.cost a (fun x => ∏ i, f i x) ≤ ∑ i, D.cost a (f i) := by
  suffices ∀ u : Finset S, D.cost a (fun x => ∏ i ∈ u, f i x) ≤ ∑ i ∈ u, D.cost a (f i) from this univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using cost_constant D a 1
  | @insert i u hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact le_trans (cost_multiply ..) (add_le_add le_rfl ih)

end BorderRank.Net
