import BorderRank.TripodBatching

/-! Appendix H. Direct sums of independent target tensors with
arbitrary distinct formats, and their behavior under degeneration. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {n : ℕ} {A B C D : Tensor K}

theorem sum_swap (A B : Tensor K) : A.sum B ⊵ B.sum A := by
  refine Deg.select Sum.swap Sum.swap Sum.swap ?_
  rintro (a|a) (b|b) (c|c) <;> rfl

def glued {α β δ : Type} (f : α → β → K) : α ⊕ δ → β ⊕ δ → K
  | .inl x,.inl y => f x y
  | .inr x,.inr y => point x y
  | _,_ => 0

theorem sum_first (d : A ⊵ B) (C : Tensor K) : A.sum C ⊵ B.sum C := by
  let g (x : Coeff K B.shape) : Coeff K (B.sum C).shape :=
    ((⟨B.shape,x⟩ : Tensor K).sum C).val
  have h : ∀ i j k, Test K B.shape (fun x => g x i j k) := by
    rintro (i|i) (j|j) (k|k) <;> first | exact Test.coord i j k | exact Test.const _
  intro p hp vanish
  apply d _ (hp.subst h)
  intro f
  let e : Maps K (A.sum C).shape (B.sum C).shape := ⟨glued f.x,glued f.y,glued f.z⟩
  suffices eq : g (f.act A.val) = e.act (A.sum C).val by rw [eq]; exact vanish e
  funext i j k
  change _ = ∑ x : A.shape.X ⊕ C.shape.X, glued f.x i x *
      ∑ y : A.shape.Y ⊕ C.shape.Y, glued f.y j y *
        ∑ z : A.shape.Z ⊕ C.shape.Z, glued f.z k z * (A.sum C).val x y z
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp [g,Maps.act,Tensor.sum,Fintype.sum_sum_type,glued]

theorem sum_pair (x : A ⊵ B) (y : C ⊵ D) : A.sum C ⊵ B.sum D :=
  (sum_first x C).trans ((sum_swap B C).trans ((sum_first y B).trans (sum_swap D B)))

theorem distribute (r : ℕ) (A B : Tensor K) :
    batch r (A.sum B) ⊵ (batch r A).sum (batch r B) := by
  let f {α β : Type} : (Fin r × α) ⊕ (Fin r × β) → Fin r × (α ⊕ β) :=
    Sum.elim (fun i => (i.1,.inl i.2)) (fun i => (i.1,.inr i.2))
  refine Deg.select f f f ?_
  rintro (i|i) (j|j) (k|k) <;> first | rfl | exact mul_zero _

theorem collect_sum (m n : ℕ) (A : Tensor K) :
    (batch m A).sum (batch n A) ⊵ batch (m+n) A := by
  let f {α : Type} (x : Fin (m+n) × α) : (Fin m × α) ⊕ (Fin n × α) :=
    Sum.elim (fun i => .inl (i,x.2)) (fun i => .inr (i,x.2)) (finSumFinEquiv.symm x.1)
  refine Deg.select f f f ?_
  intro i j k
  have e (x y : Fin (m+n)) : x=y ↔ finSumFinEquiv.symm x = finSumFinEquiv.symm y :=
    finSumFinEquiv.symm.apply_eq_iff_eq.symm
  change _ = (if i.1=j.1 ∧ j.1=k.1 then (1:K) else 0) * _
  simp only [e i.1 j.1,e j.1 k.1]
  unfold f
  cases finSumFinEquiv.symm i.1 <;> cases finSumFinEquiv.symm j.1 <;>
    cases finSumFinEquiv.symm k.1 <;> simp [unitTensor,Tensor.sum]

def direct (T : Fin n → Tensor K) : Tensor K where
  shape := frame (fun i => (T i).shape)
  val i j k := if e : j.1 = i.1 then
    if d : k.1 = i.1 then
      (T i.1).val i.2 (e ▸ j.2) (d ▸ k.2)
    else 0 else 0

theorem direct_first (T : Fin (n+1) → Tensor K) :
    direct T ⊵ (T 0).sum (direct fun i : Fin n => T i.succ) := by
  let f {A : Fin (n+1) → Type} : A 0 ⊕ (Σ i : Fin n,A i.succ) → Σ i,A i :=
    Sum.elim (fun x => ⟨0,x⟩) (fun y => ⟨y.1.succ,y.2⟩)
  refine Deg.select (f (A:=fun i => (T i).shape.X)) (f (A:=fun i => (T i).shape.Y))
    (f (A:=fun i => (T i).shape.Z)) ?_
  rintro (x|⟨i,x⟩) (y|⟨j,y⟩) (z|⟨k,z⟩) <;> try simp [direct,f,Tensor.sum]
  · intro h; exact (i.succ_ne_zero h.symm).elim
  · intro h; exact (i.succ_ne_zero h.symm).elim
  · intro _ h; exact (i.succ_ne_zero h.symm).elim
  by_cases ij : j = i
  · subst j
    by_cases ik : k = i
    · subst k; simp
    simp [ik]
  simp [ij]

theorem direct_batch (T : Fin n → Tensor K) (M : Tensor K) (l : Fin n → ℕ) (k : ℕ)
    (f : ∀ i, batch k (T i) ⊵ batch (l i) M) :
    batch k (direct T) ⊵ batch (∑ i,l i) M := by
  induction n with
  | zero =>
    rw [Fintype.sum_empty]
    refine Deg.select (fun i => Fin.elim0 i.1) (fun j => Fin.elim0 j.1)
      (fun t => Fin.elim0 t.1) (fun x => Fin.elim0 x.1)
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((direct_first T).left _).trans ((distribute _ _ _).trans
      ((sum_pair (f 0) (ih (fun i => T i.succ) (fun i => l i.succ) (fun i => f i.succ))).trans
        (collect_sum _ _ _)))

end BorderRank.Tripod.Sharing
