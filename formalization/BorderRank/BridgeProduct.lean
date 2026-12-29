import BorderRank.BridgeTensor

/-! The embedding of coordinate tensors respects products,
direct sums, scalar units and restrictions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BorderRank.Bridge
open OAI.LinearAlgebra.MatrixExponent Finset
open scoped Classical
variable {K : Type} [Field K]

def atThree {X : Fin 3 → Sort*} (a : X 0) (b : X 1) (c : X 2) : ∀ i, X i
  | 0 => a
  | 1 => b
  | 2 => c

def asTriple (I : Format) : (∀ i, leg I i) ≃ (I.X × I.Y × I.Z) where
  toFun x := (x 0,x 1,x 2)
  invFun x := atThree x.1 x.2.1 x.2.2
  left_inv x := by funext i;fin_cases i <;> rfl
  right_inv _ := rfl

theorem diagonal (K : Type) [Field K] (n : ℕ) : tensor (unitTensor K n) = n := by
  rw [← Spectral.Tensor.diag_fin]
  apply Spectral.Tensor.ofRaw_eq
  refine Spectral.Raw.equiv_coeff (atThree (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)) ?_
  intro x
  rw [raw_coeff]
  simp only [Spectral.Raw.coeff,Fin.prod_univ_three]
  let a : Fin n := x 0
  let b : Fin n := x 1
  let c : Fin n := x 2
  change (if a = b ∧ b = c then 1 else 0 : K) =
    ∑ i : Fin n, (if a = i then 1 else 0) * (if b = i then 1 else 0) *
      (if c = i then 1 else 0)
  simp
  split_ifs <;> grind

theorem product (A B : Tensor K) : tensor (A.prod B) = tensor A * tensor B := by
  apply Spectral.Tensor.ofRaw_eq
  refine Spectral.Raw.equiv_coeff (atThree (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)) ?_
  intro x
  rw [raw_coeff,Spectral.Raw.coeff_mul,raw_coeff,raw_coeff]
  rfl

theorem addition (A B : Tensor K) : tensor (A.sum B) = tensor A + tensor B := by
  apply Spectral.Tensor.ofRaw_eq
  let e : ∀ i, (raw (A.sum B)).leg i ≃ (raw A+raw B).leg i :=
    atThree (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Spectral.Raw.equiv_coeff e
  intro x
  rw [raw_coeff]
  let X := raw A
  let Y := raw B
  let u (i : Fin 3) : X.leg i ⊕ Y.leg i := e i (x i)
  change (A.sum B).val (u 0) (u 1) (u 2) =
    ∑ j : X.term ⊕ Y.term, ∏ i : Fin 3, (X+Y).factor j i (u i)
  have left (j : X.term) (i : Fin 3) (z : X.leg i ⊕ Y.leg i) :
      (X+Y).factor (.inl j) i z = Sum.elim (X.factor j i) (fun _ => 0) z := rfl
  have right (j : Y.term) (i : Fin 3) (z : X.leg i ⊕ Y.leg i) :
      (X+Y).factor (.inr j) i z = Sum.elim (fun _ => 0) (Y.factor j i) z := rfl
  simp only [Fintype.sum_sum_type,left,right,Fin.prod_univ_three]
  rcases u 0 with a|a <;> rcases u 1 with b|b <;> rcases u 2 with c|c <;>
    simp [Tensor.sum]
  · have v := raw_coeff A (atThree a b c)
    rw [Spectral.Raw.coeff] at v
    simp only [Fin.prod_univ_three] at v
    exact v.symm
  · have v := raw_coeff B (atThree a b c)
    rw [Spectral.Raw.coeff] at v
    simp only [Fin.prod_univ_three] at v
    exact v.symm

theorem restrict (A : Tensor K) {I : Format} (m : Maps K A.shape I) :
    tensor ⟨I,m.act A.val⟩ ≤ tensor A := by
  rw [tensor,tensor,Spectral.Tensor.ofRaw_le,Spectral.Raw.restricts_iff]
  refine ⟨atThree m.x m.y m.z,?_⟩
  intro x
  simp only [raw_coeff,Fin.prod_univ_three]
  rw [← Equiv.sum_comp (show ((A.shape.X × A.shape.Y × A.shape.Z) ≃ (∀ i, (raw A).leg i)) from (asTriple A.shape).symm),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Maps.act,mul_sum,mul_assoc]
  rfl

def spectrum (f : Spectral.Tensor K (Fin 3) →+* ℝ) (hf : Monotone f) : Spectrum K :=
  PreSpectrum.toSpectrum
    { f := f ∘ tensor
      nonneg := fun T => by simpa using hf (Spectral.Tensor.zero_le (tensor T))
      diag := fun n => by simp [diagonal]
      sum := fun A B => (congrArg f (addition A B)).trans (f.map_add _ _)
      mul := fun A B => (congrArg f (product A B)).trans (f.map_mul _ _)
      restrict := fun A _ m => hf (restrict A m) }

end BorderRank.Bridge
