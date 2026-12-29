import BorderRank.SteeringRestore

/-!
Tensor bookkeeping for multiple sectors.  Independent copies have a
diagonal index on all three legs, whereas the two readers of a wire have
a common index and the held leg has none.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {A B D : Tensor F} {m n q J V W : ℕ}

abbrev copies (n : ℕ) (A : Tensor F) := (diag F n).prod A
abbrev wired (n : ℕ) (A : Tensor F) := (ThinMatmul.Border.dot F n).prod A

theorem independently (n : ℕ) (h : Deg A B) : Deg (copies n A) (copies n B) :=
  (Deg.refl _).prod h

theorem independently_both (n : ℕ) (h : Deg A (B.sum D)) :
    Deg (copies n A) ((copies n B).sum (copies n D)) := by
  apply (Deg.swap ..).trans
  apply (h.branch _).trans
  exact (Deg.swap ..).sum (Deg.swap ..)

theorem no_copies (A B : Tensor F) : Deg A (copies 0 B) := by
  exact Deg.select (fun x => Fin.elim0 x.1) (fun x => Fin.elim0 x.1)
    (fun x => Fin.elim0 x.1) (fun x => Fin.elim0 x.1)

theorem copy_le (A : Tensor F) (h : n ≤ m) : Deg (copies m A) (copies n A) :=
  ((Ranked.mono (m:=n) (A:=diag F n) (Deg.refl _) h).keep A)

theorem groups (A : Tensor F) (h : n*m ≤ J) : Deg (copies J A) (copies n (copies m A)) :=
  ((Ranked.mono (diag_prod F n m) h).keep A).trans (Deg.assoc ..)

theorem wire_le (A : Tensor F) (h : n ≤ m) : Deg (wired m A) (wired n A) := by
  apply Deg.keep
  refine Deg.select id (Fin.castLE h) (Fin.castLE h) ?_
  intro x y z
  simp [Fin.ext_iff]

theorem wire_prod (F : Type u) [Field F] (h : W ≤ n*m) :
    Deg ((ThinMatmul.Border.dot F n).prod (ThinMatmul.Border.dot F m))
      (ThinMatmul.Border.dot F W) := by
  let e := fun t => divmod n m (Fin.castLE h t)
  have he (i j : Fin W) : (e i).1 = (e j).1 ∧ (e i).2 = (e j).2 ↔ i=j := by
    rw [← Prod.ext_iff]
    simp [e,Fin.ext_iff]
  refine Deg.select (fun _ => ((),())) e e ?_
  intro x y z
  have hh := he y z
  dsimp only [Tensor.prod,ThinMatmul.Border.dot]
  split_ifs <;> simp <;> tauto

theorem wires (h : Deg (copies q A) (B.prod (ThinMatmul.Border.dot F W)))
    (cap : V ≤ m*W) :
    Deg (copies q (wired m A)) (wired V B) := by
  apply (independently _ (Deg.swap ..)).trans
  apply (Deg.unassoc ..).trans
  apply (h.keep _).trans
  apply (Deg.swap ..).trans
  apply (Deg.unassoc ..).trans
  apply (Deg.exchange ..).trans
  exact (wire_prod F cap).keep _

theorem join_copies (A : Tensor F) (m n : ℕ) :
    Deg ((copies m A).sum (copies n A)) (copies (m+n) A) := by
  let e : Fin (m+n) ≃ Fin m ⊕ Fin n := (Fintype.equivFinOfCardEq (by simp)).symm
  let x (z : Fin (m+n) × A.L) : (Fin m × A.L) ⊕ (Fin n × A.L) :=
    Sum.map (fun i => (i,z.2)) (fun i => (i,z.2)) (e z.1)
  let y (z : Fin (m+n) × A.M) : (Fin m × A.M) ⊕ (Fin n × A.M) :=
    Sum.map (fun i => (i,z.2)) (fun i => (i,z.2)) (e z.1)
  let z (t : Fin (m+n) × A.R) : (Fin m × A.R) ⊕ (Fin n × A.R) :=
    Sum.map (fun i => (i,t.2)) (fun i => (i,t.2)) (e t.1)
  refine Deg.select x y z ?_
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨l,w⟩
  simp only [x,y,z,copies,Tensor.prod,diag]
  simp only [← e.apply_eq_iff_eq (x:=i) (y:=j),← e.apply_eq_iff_eq (x:=j) (y:=l)]
  cases e i <;> cases e j <;> cases e l <;> simp [Tensor.sum]

end BorderRank.Steering
