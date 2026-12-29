import BorderRank.NetBundle
import BorderRank.NetTransport

/-! # The cost of moving output indices to the three tips -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real Finset Tripod Tripod.Cycle
open Rectangle (Twig)
open scoped Classical
variable {K α : Type} [Field K]

theorem pos_distance (h : Arms) (x y : ℝ) (hx : 0 < x) (ux : x ≤ 1)
    (hy : 0 < y) (uy : y ≤ 1) (i : Fin 3) :
    dist (positions h x y i) (positions h 1 1 i) =
      (1-(if i=0 then x else y))*Bridge.marks h i := by
  have a := Bridge.marks_pos h i
  have p : 0 < (if i=0 then x else y) := by split <;> assumption
  have q : (if i=0 then x else y) ≤ 1 := by split <;> assumption
  rw [Twig.dist_eq]
  simp only [positions,ite_true,Twig.radius,ite_self,mul_one,max_eq_left (mul_pos a p).le,
    max_eq_left a.le,abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right a.le q))]
  ring

theorem freight_three (h : Arms) (I : Format) (x y : ℝ) (hx : 0 < x) (ux : x ≤ 1)
    (hy : 0 < y) (uy : y ≤ 1) :
    (three I (positions h x y)).freight (positions h 1 1) = deliver h I x y := by
  change (∑ i : Fin 3, dist (positions h x y i) (positions h 1 1 i) *
    logb 2 (Fintype.card (Bridge.leg I i))) = _
  simp_rw [pos_distance h x y hx ux hy uy]
  rw [Fin.sum_univ_three]
  simp only [ite_true,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    ite_false]
  change (1-x)*h.X*logb 2 (Fintype.card I.X) + (1-y)*h.Y*logb 2 (Fintype.card I.Y) +
    (1-y)*h.Z*logb 2 (Fintype.card I.Z) = _
  unfold deliver
  ring

theorem deliver_right (h : Arms) (a : Prices.Atlas K Twig) (A : Chart Twig α) (I : Format)
    (x y : ℝ) (f : α × Triple I → K) (hx : 0 < x) (ux : x ≤ 1) (hy : 0 < y) (uy : y ≤ 1) :
    (A.join (three I (positions h 1 1))).cost a f ≤
      (A.join (three I (positions h x y))).cost a f + deliver h I x y := by
  let B := three I (positions h x y)
  let v : (A.join B).I → Twig := Sum.elim A.pos (positions h 1 1)
  have e : (A.join B).freight v = deliver h I x y := by
    erw [Chart.freight_join,A.freight_stay,zero_add,freight_three h I x y hx ux hy uy]
  rw [← e]
  exact (A.join B).transport a f v

theorem deliver_pair (h : Arms) (a : Prices.Atlas K Twig) (A : Chart Twig α)
    (U D I H : Format) (E : Ends) (f : α × Triple U × Triple D × Triple I × Triple H → K)
    (h₁ : 0 < E.xp) (h₂ : E.xp ≤ 1) (h₃ : 0 < E.yp) (h₄ : E.yp ≤ 1)
    (h₅ : 0 < E.xm) (h₆ : E.xm ≤ 1) (h₇ : 0 < E.ym) (h₈ : E.ym ≤ 1) :
    (A.join ((three U (positions h 1 1)).join ((three D (positions h 1 1)).join
      ((three I (positions h 1 1)).join (three H (positions h 1 1)))))).cost a f ≤
    (A.join ((three U (positions h 1 1)).join ((three D (positions h 1 1)).join
      ((three I (positions h E.xp E.yp)).join (three H (positions h E.xm E.ym)))))).cost a f +
      deliver h I E.xp E.yp + deliver h H E.xm E.ym := by
  let p := positions h 1 1
  let B := A.join ((three U p).join ((three D p).join
    ((three I (positions h E.xp E.yp)).join (three H (positions h E.xm E.ym)))))
  let v : B.I → Twig := Sum.elim A.pos (Sum.elim p (Sum.elim p (Sum.elim p p)))
  have e : B.freight v = deliver h I E.xp E.yp + deliver h H E.xm E.ym := by
    unfold B v
    erw [Chart.freight_join,Chart.freight_join,Chart.freight_join,Chart.freight_join,
      A.freight_stay,(three U p).freight_stay,(three D p).freight_stay,
      freight_three h I _ _ h₁ h₂ h₃ h₄, freight_three h H _ _ h₅ h₆ h₇ h₈,
      zero_add,zero_add,zero_add]
  rw [add_assoc,← e]
  exact B.transport a f v

end BorderRank.Net
