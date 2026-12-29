import BorderRank.Geometry
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-! Concrete copy counts in the coordinate model. -/
noncomputable section
namespace BorderRank
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
universe u
variable {K : Type u} [Field K] {A B : Tensor K} {a b c d e f r s m n : ℕ}

theorem Maps.diagonal (f : Maps K (unitTensor K r).shape A.shape) (i j k) :
    f.act (unitTensor K r).val i j k = ∑ l, f.x i l * (f.y j l * f.z k l) := by
  simp [Maps.act, unitTensor, ite_and, mul_ite]

/-- Expanding the first two legs into coordinates gives an exact formula. -/
theorem exact_expansion (A : Tensor K) :
    ∃ f : Maps K (unitTensor K (Fintype.card A.shape.X * Fintype.card A.shape.Y)).shape
      A.shape, f.act (unitTensor K _).val = A.val := by
  let e : A.shape.X × A.shape.Y ≃ Fin (Fintype.card A.shape.X * Fintype.card A.shape.Y) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod])
  refine ⟨⟨fun i x => point i (e.symm x).1, fun j y => point j (e.symm y).2,
    fun k z => A.val (e.symm z).1 (e.symm z).2 k⟩, ?_⟩
  funext i j k
  rw [Maps.diagonal, ← Equiv.sum_comp e]
  simp [Fintype.sum_prod_type,point,ite_mul]

theorem hasFormula (A : Tensor K) : ∃ n, unitTensor K n ⊵ A := by
  obtain ⟨f,h⟩ := exact_expansion A
  exact ⟨_,Deg.exactImage f h⟩

/-- Border rank using Zariski closure over the coefficient field K. -/
def br (A : Tensor K) : ℕ := Nat.find (hasFormula A)

theorem realizes (A : Tensor K) : unitTensor K (br A) ⊵ A := Nat.find_spec (hasFormula A)

theorem br_le (h : unitTensor K n ⊵ A) : br A ≤ n := Nat.find_min' _ h

theorem br_le_iff : br A ≤ n ↔ unitTensor K n ⊵ A :=
  ⟨fun h => (unitTensor.mono K h).trans (realizes A), br_le⟩

theorem Deg.mono (h : A ⊵ B) : br B ≤ br A := br_le ((realizes A).trans h)

theorem br_prod (A B : Tensor K) : br (A.prod B) ≤ br A * br B :=
  br_le ((unitTensor.split K _ _).trans ((realizes A).prod (realizes B)))

theorem br_batch (A : Tensor K) (n : ℕ) : br (batch n A) ≤ n * br A :=
  br_le ((unitTensor.split K _ _).trans ((realizes A).left _))

theorem Deg.one (A : Tensor K) : batch 1 A ⊵ A := by
  refine Deg.select (fun i => (0,i)) (fun j => (0,j)) (fun k => (0,k)) ?_
  intro i j k
  simp

theorem Deg.unone (A : Tensor K) : A ⊵ batch 1 A := by
  refine Deg.select Prod.snd Prod.snd Prod.snd ?_
  intro i j k
  have h (x y : Fin 1) : x = y := Subsingleton.elim _ _
  simp [unitTensor, h i.1 j.1, h j.1 k.1]

theorem br_one (A : Tensor K) : br (batch 1 A) = br A :=
  le_antisymm (Deg.unone _).mono (Deg.one _).mono

/-- The tensor of the form ∑ Xᵢⱼ Yⱼₖ Zᵢₖ. -/
@[reducible] def mm (K : Type u) [Field K] (a b c : ℕ) : Tensor K where
  shape := ⟨Fin a × Fin b, Fin b × Fin c, Fin a × Fin c⟩
  val x y z := if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

abbrev square (K : Type u) [Field K] (n : ℕ) := mm K n n n

theorem mm_crop (K : Type u) [Field K] (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    mm K d e f ⊵ mm K a b c := by
  refine Deg.select (fun i => (Fin.castLE ha i.1,Fin.castLE hb i.2))
    (fun j => (Fin.castLE hb j.1,Fin.castLE hc j.2))
    (fun k => (Fin.castLE ha k.1,Fin.castLE hc k.2)) ?_
  intro i j k
  simp

private def splitIndex (a b : ℕ) : Fin (a*b) ≃ Fin a × Fin b :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private theorem split_iff {a b : ℕ} (i j : Fin (a*b)) :
    i = j ↔ (splitIndex a b i).1 = (splitIndex a b j).1 ∧
      (splitIndex a b i).2 = (splitIndex a b j).2 := by
  rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]

theorem mm_multiply (K : Type u) [Field K] (a b c d e f : ℕ) :
    (mm K a b c).prod (mm K d e f) ⊵ mm K (a*d) (b*e) (c*f) := by
  let x := splitIndex a d
  let y := splitIndex b e
  let z := splitIndex c f
  refine Deg.select (fun i => (((x i.1).1,(y i.2).1),(x i.1).2,(y i.2).2))
    (fun j => (((y j.1).1,(z j.2).1),(y j.1).2,(z j.2).2))
    (fun k => (((x k.1).1,(z k.2).1),(x k.1).2,(z k.2).2)) ?_
  rintro ⟨i,j⟩ ⟨l,v⟩ ⟨w,t⟩
  simp only [x,y,z,split_iff i w,split_iff j l,split_iff v t]
  split_ifs <;> simp_all

/-- Group the outer formula's entries into packets. The last packet may
contain unused indices. This also works when there are multiple outputs. -/
theorem group (A B : Tensor K) (a r m : ℕ) (h : a * br B ≤ m * r) :
    br (batch a (A.prod B)) ≤ m * br (batch r A) := by
  have h₁ : batch m (batch r A) ⊵ batch (m*r) A :=
    (Deg.unassoc _ _ _).trans ((unitTensor.join K m r).right _)
  have h₂ : batch (m*r) A ⊵ batch (a * br B) A :=
    (unitTensor.mono K h).right _
  have h₃ : batch (a * br B) A ⊵ batch a (A.prod B) :=
    ((unitTensor.split K a (br B)).right A).trans ((Deg.assoc _ _ _).trans
      ((((realizes B).right A).trans (Deg.swap B A)).left _))
  exact (h₁.trans (h₂.trans h₃)).mono.trans (br_batch _ _)

theorem mm_group (K : Type u) [Field K] (a b c d e f s r m : ℕ)
    (h : s * br (mm K d e f) ≤ m * r) :
    br (batch s (mm K (a*d) (b*e) (c*f))) ≤ m * br (batch r (mm K a b c)) :=
  ((mm_multiply K a b c d e f).left _).mono.trans
    (group (mm K a b c) (mm K d e f) s r m h)
