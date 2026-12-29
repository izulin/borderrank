import BorderRank.NetProduct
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

def Reads (A : Chart P α) (D : Chart P β) (l : β → α) :=
  ∀ p x y, D.sees p x y → A.sees p (l x) (l y)

omit [PseudoMetricSpace P] in
theorem Factors.test {Q : β → α → Prop} (p : P) (q : ∀ x x' y y', D.sees p x x' →
    A.sees p y y' → (Q x y ↔ Q x' y')) :
    Factors A D (fun x y => if Q x y then (1:K) else 0) := by
  exact .loc p (fun x x' y y' e h => by simp only [q x x' y y' e h])

omit [PseudoMetricSpace P] in
theorem Factors.select {l : β → α} (q : Reads A D l) :
    Factors A D (fun x y => if y=l x then (1:K) else 0) := by
  have e : ∀ x y, (if y=l x then (1:K) else 0) =
      ∏ i, (if A.read y i=A.read (l x) i then (1:K) else 0) := by
    intro x y
    by_cases h : y = l x
    · subst y;simp
    rw [ite_eq_right h]
    have n : ¬∀ i, A.read y i = A.read (l x) i :=
      fun a => h (A.read.injective (funext a))
    obtain ⟨i,hi⟩ := not_forall.mp n
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp_rw [e]
  refine Factors.prod (fun i => .loc (A.pos i) ?_)
  intro x x' y y' h b
  rw [q _ _ _ h i rfl,b i rfl]

theorem pull [Fintype α] {l : β → α} (q : Reads A D l)
    {f : α → K} {g : β → K} (e : ∀ x, g x = f (l x)) :
    D.cost a g ≤ A.cost a f := by
  refine (Factors.select q).cost a ?_
  intro x
  simp [e,ite_mul]

theorem same_price (A : Chart P α) (D : Chart P β) (a : Prices.Atlas K P)
    (f : α → K) (g : β → K) [Fintype α] [Fintype β] (l : β ≃ α)
    (h : ∀ p x y, D.sees p x y ↔ A.sees p (l x) (l y)) (e : ∀ x, g x = f (l x)) :
    D.cost a g = A.cost a f := by
  refine le_antisymm (pull (l:=l) (fun p x y => (h p x y).mp) e)
    (pull (l:=l.symm) ?_ ?_)
  · intro p x y;rw [h];simp
  intro x;rw [e];simp
end BorderRank.Net
