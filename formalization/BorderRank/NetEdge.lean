import BorderRank.NetThree

/-! The equality test between two arbitrary finite alphabets is a wire. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Finset
open scoped Classical
variable {P K α : Type} [Field K]

def wire (p q : P) (α : Type) [Fintype α] := (Chart.one p α).join (Chart.one q α)

def equal (K : Type) [Field K] {α : Type} (x : α × α) : K := if x.1=x.2 then 1 else 0

theorem repr_wire (p q : P) (α : Type) [Fintype α] :
    Spectral.Tensor.ofRaw ((wire p q α).repr (equal K)) =
      Spectral.Tensor.wire K (Sum.inl ()) (Sum.inr ()) (Fintype.card α) := by
  let n := Fintype.card α
  apply Spectral.Tensor.ofRaw_eq
  let e : ∀ i, ((wire p q α).repr (equal K)).leg i ≃ Fin n :=
    Sum.rec (fun _ => Fintype.equivFin α) (fun _ => Fintype.equivFin α)
  refine Spectral.Raw.equiv_coeff e fun x => ?_
  let a : α := x (Sum.inl ())
  let b : α := x (Sum.inr ())
  have ea : ((wire p q α).repr (equal K)).coeff x = equal K (a,b) :=
    Spectral.Raw.coeff_ofTable _ _ _
  rw [ea]
  change equal K (a,b) =
    ∑ i : Fin n, ∏ j : Unit ⊕ Unit,
      if e j (x j) = Spectral.Raw.port {Sum.inl (),Sum.inr ()} j i then 1 else 0
  rw [show ({Sum.inl (),Sum.inr ()} : Finset (Unit ⊕ Unit)) = univ by decide]
  simp only [Spectral.Raw.port,mem_univ,ite_true,Fintype.prod_sum_type,Fintype.prod_unique]
  change equal K (a,b) =
    ∑ i : Fin n, (if Fintype.equivFin α a=i then 1 else 0) *
      (if Fintype.equivFin α b=i then 1 else 0)
  simp [equal,eq_comm]

theorem wire_zero (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (a b : S) : Spectral.Tensor.wire K a b 0 = 0 := by
  refine le_antisymm ?_ (Spectral.Tensor.zero_le _)
  change (0 : Spectral.Raw K S).Restricts (Spectral.Raw.wire K a b 0)
  rw [Spectral.Raw.zero_restricts_iff]
  intro x
  exact Fin.elim0 (x a)

end BorderRank.Net
