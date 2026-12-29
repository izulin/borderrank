import BorderRank.SteeringFinish

/-! Regrouping finite direct sums of coordinate tensors. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Stock
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {A B C : Tensor F} {α : Type}

abbrev empty (F : Type u) [Field F] := diag F 0

theorem discard (A : Tensor F) : Deg A (empty F) :=
  Deg.select Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)

theorem left_empty (A : Tensor F) : Deg A ((empty F).sum A) := by
  let u {I : Type} : Fin 0 ⊕ I → I := Sum.elim Fin.elim0 id
  refine Deg.select u u u ?_
  rintro (x|x) (y|y) (z|z) <;> first | exact Fin.elim0 x | exact Fin.elim0 y | exact Fin.elim0 z | rfl

theorem right_empty (A : Tensor F) : Deg A (A.sum (empty F)) :=
  (left_empty A).trans (Deg.swap_sum ..)

theorem assoc (A B C : Tensor F) : Deg ((A.sum B).sum C) (A.sum (B.sum C)) := by
  refine Deg.select (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (Equiv.sumAssoc _ _ _).symm ?_
  rintro (_|_|_) (_|_|_) (_|_|_) <;> rfl

theorem unassoc (A B C : Tensor F) : Deg (A.sum (B.sum C)) ((A.sum B).sum C) := by
  refine Deg.select (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) ?_
  rintro ((_ | _)|_) ((_ | _)|_) ((_ | _)|_) <;> rfl

theorem split_copies (A : Tensor F) (m n : ℕ) :
    Deg (copies (m+n) A) ((copies m A).sum (copies n A)) :=
  ((show Deg (diag F (m+n)) ((diag F m).sum (diag F n)) from
      diag_sum ..).keep _).trans (Deg.distrib ..)

theorem copy_none (A : Tensor F) : Deg (copies 0 A) (empty F) := discard _

def stock (T : α → Tensor F) : List α → Tensor F
  | [] => empty F
  | x::l => (T x).sum (stock T l)

variable {T : α → Tensor F} {l r : List α}

theorem append (T : α → Tensor F) (l r : List α) :
    Deg (stock T (l++r)) ((stock T l).sum (stock T r)) := by
  induction l with
  | nil => exact left_empty _
  | cons x l ih => exact ((Deg.refl _).sum ih).trans (unassoc ..)

theorem join (T : α → Tensor F) (l r : List α) :
    Deg ((stock T l).sum (stock T r)) (stock T (l++r)) := by
  induction l with
  | nil => exact Deg.dropL ..
  | cons x l ih => exact (assoc ..).trans ((Deg.refl _).sum ih)

theorem perm (h : l.Perm r) : Deg (stock T l) (stock T r) := by
  induction h with
  | nil => exact Deg.refl _
  | cons x _ ih => exact (Deg.refl _).sum ih
  | swap x y l =>
    exact (unassoc ..).trans (((Deg.swap_sum ..).sum (Deg.refl _)).trans (assoc ..))
  | trans _ _ il ir => exact il.trans ir

theorem gather (T : α → Tensor F) (x : α) (n : ℕ) :
    Deg (stock T (List.replicate n x)) (copies n (T x)) := by
  induction n with
  | zero => exact no_copies ..
  | succ n ih =>
    rw [List.replicate_succ]
    apply ((Deg.refl (T x)).sum ih).trans
    apply (Deg.swap_sum ..).trans
    have h : Deg (T x) (copies 1 (T x)) := by
      refine Deg.select Prod.snd Prod.snd Prod.snd ?_
      intro a b c
      have e : a.1 = b.1 := Subsingleton.elim _ _
      have e' : b.1 = c.1 := Subsingleton.elim _ _
      simp [copies,Tensor.prod,diag,e,e']
    exact ((Deg.refl _).sum h).trans (join_copies ..)

theorem spread (T : α → Tensor F) (x : α) (n : ℕ) :
    Deg (copies n (T x)) (stock T (List.replicate n x)) := by
  induction n with
  | zero => exact discard _
  | succ n ih =>
    rw [List.replicate_succ]
    have h : Deg (copies 1 (T x)) (T x) := by
      refine Deg.select (fun i => (0,i)) (fun i => (0,i)) (fun i => (0,i)) ?_
      intro i j k; simp [copies,Tensor.prod,diag]
    exact (split_copies _ n 1).trans ((ih.sum h).trans (Deg.swap_sum ..))

theorem use_one {x : α} (h : x ∈ l) : Deg (stock T l) (T x) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with e|h
    · subst y; exact Deg.dropR ..
    · exact (Deg.dropL ..).trans (ih h)

end BorderRank.Steering.Stock
