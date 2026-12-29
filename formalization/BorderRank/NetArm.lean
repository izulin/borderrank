import BorderRank.NetMessages
import BorderRank.TripodControl

/-! The common name is copied from the center to the inner
site. Only a map depending on that name at the tip needs a second copy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Finset Real Tripod.Moving
open scoped Classical
variable {P α β K : Type} [Field K] [PseudoMetricSpace P]
    {a : Prices.Atlas K P} {A : Chart P α} {D : Chart P β}
    {S V M : Type} [Fintype M] {J R : ℕ}

def armCost (o p q : P) (M : Type) [Fintype M] (J : ℕ) (u : Bool) :=
  dist p q*logb 2 (Fintype.card M) +
    (if u then dist p q*logb 2 J else 0) + dist o p*logb 2 J

theorem arm (o p q : P) (j : α → Fin J) (t : α → S → Fin R) (v : β → V)
    (hj : ∀ x y, A.sees o x y → j x = j y)
    (hv : ∀ x y, D.sees q x y → v x = v y)
    {inside : S → Bool} {full : Bool} {F : Fin J → (S → Fin R) → V → K}
    (ht : ∀ x y, A.sees p x y → ∀ i, inside i = true → t x i = t y i)
    (hu : ∀ x y, A.sees q x y → ∀ i, inside i = false → t x i = t y i)
    (h : Local M inside full F) :
    Relay a A D (fun x y => F (j y) (t y) (v x)) (armCost o p q M J full) := by
  obtain ⟨l,r,hl,hr,eq⟩ := h
  let B := A.join (Chart.one p (Fin J))
  have recd : Relay a B D (fun x y => F y.2 (t y.1) (v x))
      (dist p q*logb 2 (Fintype.card M) + (if full then dist p q*logb 2 J else 0)) := by
    cases full
    · have k : Relay a B D
          (fun x y => ∑ m, l y.2 (t y.1) m * r y.2 (t y.1) m (v x))
          (dist p q*logb 2 (Fintype.card M)) := by
        refine Relay.message (fun y : α × Fin J => l y.2 (t y.1))
          (fun x y m => r y.2 (t y.1) m (v x)) ?_ ?_
        · intro y y' e
          obtain ⟨left,right⟩ := (A.visible _).mp e
          rw [seeOne right,hl _ _ _ (ht _ _ left)]
        intro x x' y y' e' e
        obtain ⟨left,_⟩ := (A.visible _).mp e
        rw [hv _ _ e',hr _ _ _ _ (by simp) (hu _ _ left)]
      simp only [Bool.false_eq_true,ite_false,add_zero]
      exact k.congr fun _ _ => (eq ..).symm
    let C := B.join (Chart.one q (Fin J))
    have k : Relay a C D
        (fun x y => ∑ m, l y.1.2 (t y.1.1) m * r y.2 (t y.1.1) m (v x))
        (dist p q*logb 2 (Fintype.card M)) := by
      refine Relay.message (fun y : (α × Fin J) × Fin J => l y.1.2 (t y.1.1))
        (fun x y m => r y.2 (t y.1.1) m (v x)) ?_ ?_
      · intro y y' e
        obtain ⟨left,right⟩ := (A.visible _).mp ((B.visible _).mp e).1
        rw [seeOne right,hl _ _ _ (ht _ _ left)]
      intro x x' y y' e' e
      obtain ⟨left,right⟩ := (B.visible _).mp e
      rw [hv _ _ e',hr _ _ _ _ (fun _ => seeOne right) (hu _ _ ((A.visible _).mp left).1)]
    have t' := k.copy (p:=p) Prod.snd (fun _ _ e => seeOne ((A.visible _).mp e).2)
    rw [Fintype.card_fin] at t'
    exact t'.congr fun _ _ => (eq ..).symm
  have r' := recd.copy j hj
  rw [Fintype.card_fin] at r'
  exact r'

end BorderRank.Net
