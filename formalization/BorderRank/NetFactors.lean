import BorderRank.NetChart
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
inductive Factors (A : Chart P α) (D : Chart P β) : (β → α → K) → Prop where
  | loc {k : β → α → K} (p : P) (h : ∀ x x' y y', D.sees p x x' → A.sees p y y' →
        k x y = k x' y') : Factors A D k
  | mul {k l} : Factors A D k → Factors A D l → Factors A D (fun x y => k x y*l x y)
variable {A : Chart P α} {D : Chart P β} {k l : β → α → K}

theorem Factors.const (t : K) : Factors A D (fun _ _ => t) :=
  .loc (A.pos (Classical.arbitrary _)) (fun _ _ _ _ _ _ => rfl)
theorem Factors.prod [Fintype S] {f : S → β → α → K} (h : ∀ i, Factors A D (f i)) :
    Factors A D (fun x y => ∏ i, f i x y) := by
  generalize (univ : Finset S) = s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact Factors.const _
  | @insert i s hi ih => simp only [prod_insert hi];exact (h i).mul ih

theorem Factors.split [Nonempty S] [Fintype S] (b : Factors A D k)
    (i : S → P) (f : A.I → S) (g : D.I → S)
    (hf : i ∘ f = A.pos) (hg : i ∘ g = D.pos) (hi : Function.Injective i) :
    ∃ L : (s : S) → ((t : {j // g j = s}) → D.leg t.val) →
        ((t : {j // f j = s}) → A.leg t.val) → K,
      ∀ x y, k x y = ∏ s, L s (D.gather g x s) (A.gather f y s) := by
  induction b with
  | @loc k p h =>
    obtain ⟨s,hs⟩ : ∃ s : S, ∀ x x' y y', D.gather g x s = D.gather g x' s →
        A.gather f y s = A.gather f y' s → k x y = k x' y' := by
      by_cases e : ∃ s, i s = p
      · obtain ⟨s,rfl⟩ := e
        exact ⟨s,fun x x' y y' a b => h _ _ _ _ ((D.localize g i hg hi).mp a)
          ((A.localize f i hf hi).mp b)⟩
      exact ⟨Classical.arbitrary _,fun x x' y y' _ _ => h _ _ _ _
        (fun j hj => (e ⟨g j,(congrFun hg j).trans hj⟩).elim)
        (fun j hj => (e ⟨f j,(congrFun hf j).trans hj⟩).elim)⟩
    let L := fun (r : S) (u : (t : {j // g j = r}) → D.leg t.val)
        (v : (t : {j // f j = r}) → A.leg t.val) =>
      if h : ∃ z : β × α, D.gather g z.1 r = u ∧ A.gather f z.2 r = v
        then k h.choose.1 h.choose.2 else 0
    refine ⟨fun j u v => if j=s then L j u v else 1,?_⟩
    intro x y
    rw [Fintype.prod_ite_eq' s (fun j => L j (D.gather g x j) (A.gather f y j))]
    have hz : ∃ z : β × α, D.gather g z.1 s = D.gather g x s ∧
        A.gather f z.2 s = A.gather f y s := ⟨(x,y),rfl,rfl⟩
    unfold L;rw [dite_eq_left hz]
    exact (hs _ _ _ _ hz.choose_spec.1 hz.choose_spec.2).symm
  | mul _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨fun i x y => u i x y*v i x y,fun x y => by dsimp only;rw [hu,hv,prod_mul_distrib]⟩
end BorderRank.Net
