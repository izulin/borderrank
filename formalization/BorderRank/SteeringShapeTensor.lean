import BorderRank.SteeringShapeExit

/-! Restore a reserved side by identifying held inputs in a direct sum.
All dimensions in the completion use the conventional matrix order. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {a b c d e f A B C r s t q m : ℕ}

theorem basic (F : Type u) [Field F] (a b c : ℕ) :
    Ranked (a*b*c) (matrix F a b c) := by
  classical
  let h : Fin (a*b*c) ≃ (Fin a × Fin b) × Fin c :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  apply Ranked.iff.mpr
  refine ⟨fun i k => if (h k).1=i then 1 else 0,
    fun i k => if (h k).1.2=i.1 ∧ (h k).2=i.2 then 1 else 0,
    fun i k => if (h k).1.1=i.1 ∧ (h k).2=i.2 then 1 else 0,0,?_⟩
  rintro ⟨i,j⟩ ⟨x,y⟩ ⟨w,z⟩
  rw [← Equiv.sum_comp h.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Prod.mk.injEq,
    ite_and,ite_mul,zero_mul,one_mul]
  simp [eq_comm]
  split_ifs <;> first | simpa using (Lead.exact (1:F)) | simpa using (Lead.exact (0:F))

theorem shrink (F : Type u) [Field F] (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    Deg (matrix F A B C) (matrix F a b c) := by
  refine Deg.select (fun i => (Fin.castLE ha i.1,Fin.castLE hb i.2))
    (fun j => (Fin.castLE hb j.1,Fin.castLE hc j.2))
    (fun k => (Fin.castLE ha k.1,Fin.castLE hc k.2)) ?_
  rintro ⟨i,j⟩ ⟨v,y⟩ ⟨w,z⟩
  simp

theorem join (F : Type u) [Field F] (a b c d e f : ℕ) :
    Deg ((matrix F a b c).prod (matrix F d e f)) (matrix F (a*d) (b*e) (c*f)) := by
  let x := divmod a d
  let y := divmod b e
  let z := divmod c f
  refine Deg.select
    (fun i => (((x i.1).1,(y i.2).1),(x i.1).2,(y i.2).2))
    (fun j => (((y j.1).1,(z j.2).1),(y j.1).2,(z j.2).2))
    (fun k => (((x k.1).1,(z k.2).1),(x k.1).2,(z k.2).2)) ?_
  rintro ⟨i,j⟩ ⟨l,m⟩ ⟨v,w⟩
  have ex : i = v ↔ (x i).1 = (x v).1 ∧ (x i).2 = (x v).2 := by
    rw [← Prod.ext_iff,x.apply_eq_iff_eq]
  have ey : j = l ↔ (y j).1 = (y l).1 ∧ (y j).2 = (y l).2 := by
    rw [← Prod.ext_iff,y.apply_eq_iff_eq]
  have ez : m = w ↔ (z m).1 = (z w).1 ∧ (z m).2 = (z w).2 := by
    rw [← Prod.ext_iff,z.apply_eq_iff_eq]
  simp only [matrix,Tensor.prod,ex,ey,ez]
  split_ifs <;> simp <;> grind

theorem identify (F : Type u) [Field F] (ha : a ≤ r*d) (b c : ℕ) :
    Deg (copies r (matrix F d b c)) (matrix F a b c) := by
  have h : Ranked r (matrix F r 1 1) := by simpa using basic F r 1 1
  apply (h.keep _).trans
  apply (join ..).trans
  rw [one_mul,one_mul]
  exact shrink _ ha le_rfl le_rfl

theorem outer (Q : Tensor F) (h : Ranked r (matrix F d e f))
    (cap : r ≤ t*q) (ha : A ≤ d*a) (hb : B ≤ e*b) (hc : C ≤ f*c)
    (s : Deg Q (copies m (copies q (matrix F a b c)))) :
    Deg (copies t Q) (copies m (matrix F A B C)) := by
  apply (independently t s).trans
  apply (Deg.unassoc ..).trans
  apply ((Deg.swap ..).keep _).trans
  apply (Deg.assoc ..).trans
  apply independently m
  apply (fuse ..).trans
  apply ((h.mono cap).keep _).trans
  exact (join ..).trans (shrink _ ha hb hc)

end BorderRank.Steering.Frame.Shape
