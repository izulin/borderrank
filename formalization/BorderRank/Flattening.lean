import BorderRank.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinantal equations for all three flattenings, including batches. -/
namespace BorderRank
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
universe u
variable {K : Type u} [Field K] {I : Format} {ι : Type} [Fintype ι]

theorem Test.prod {p : Coeff K I → ι → K} (hp : ∀ i, Test K I (fun t => p t i)) :
    Test K I (fun t => ∏ i, p t i) := by
  suffices ∀ s : Finset ι, Test K I (fun t => ∏ i ∈ s, p t i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Test.const (I := I) (1 : K)
  | @insert a s ha ih => simpa only [Finset.prod_insert ha] using (hp a).mul ih

theorem Test.det {p : Coeff K I → Matrix ι ι K}
    (hp : ∀ i j, Test K I (fun t => p t i j)) :
    Test K I (fun t => (p t).det) := by
  simp_rw [Matrix.det_apply']
  exact Test.sum fun _ => (Test.const _).mul (Test.prod fun _ => hp _ _)

theorem det_low {r : ℕ} (h : r < Fintype.card ι)
    (M : Matrix ι ι K) (u v : ι → Fin r → K)
    (eq : ∀ i j, M i j = ∑ a, u i a * v j a) : M.det = 0 := by
  let D := Fintype.card ι - r
  let e : Fin r ⊕ Fin D ≃ ι :=
    Fintype.equivOfCardEq (by simp [D, Nat.add_sub_of_le h.le])
  let L : Matrix ι ι K := Matrix.of fun i j => Sum.elim (u i) (fun _ => 0) (e.symm j)
  let R : Matrix ι ι K := Matrix.of fun i j => Sum.elim (v j) (fun _ => 0) (e.symm i)
  have he : M = L * R := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    simp [L,R,Fintype.sum_sum_type,eq]
  let z : Fin D := ⟨0, Nat.sub_pos_of_lt h⟩
  have hl : L.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (e (.inr z)) fun i => by simp [L]
  rw [he, Matrix.det_mul, hl, zero_mul]

theorem minor_le (A : Tensor K) (p : Coeff K A.shape → Matrix ι ι K)
    (hp : ∀ i j, Test K A.shape (fun t => p t i j))
    (hA : p A.val = 1)
    (hm : ∀ r (f : Maps K (unitTensor K r).shape A.shape),
      ∃ u v : ι → Fin r → K, ∀ i j,
        p (f.act (unitTensor K r).val) i j = ∑ a, u i a * v j a) :
    Fintype.card ι ≤ br A := by
  by_contra! h
  have hzero := realizes A _ (Test.det hp) fun f => by
    obtain ⟨u,v,e⟩ := hm _ f
    exact det_low h _ u v e
  rw [hA, Matrix.det_one] at hzero
  exact one_ne_zero hzero

/-- Fix the middle index and read the identity on the ac leg. -/
theorem flatten_ac (K : Type u) [Field K] (r a b c : ℕ) (hb : 0 < b) :
    r * (a*c) ≤ br (batch r (mm K a b c)) := by
  let ι := Fin r × Fin a × Fin c
  let A := batch r (mm K a b c)
  let z : Fin b := ⟨0,hb⟩
  let p : Coeff K A.shape → Matrix ι ι K := fun t => Matrix.of fun i j =>
    t (i.1,i.2.1,z) (i.1,z,i.2.2) j
  rw [show r*(a*c) = Fintype.card ι by simp [ι]]
  apply minor_le A p (fun _ _ => .coord _ _ _)
  · ext i j
    obtain ⟨i,u,v⟩ := i
    obtain ⟨j,s,t⟩ := j
    simp [p,A,unitTensor,Matrix.one_apply,ite_and]
    split_ifs <;> grind
  intro n f
  refine ⟨fun i l => f.x (i.1,i.2.1,z) l * f.y (i.1,z,i.2.2) l, f.z, ?_⟩
  intro i j
  exact (Maps.diagonal (A := A) (r := n) f (i.1,i.2.1,z) (i.1,z,i.2.2) j).trans
    (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
