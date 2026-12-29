import BorderRank.NetFanoutMaps
import BorderRank.NetProduct

/-! # Costs of the two local maps on either side of delivery -/
noncomputable section
namespace BorderRank.Net.Fan
open OAI.LinearAlgebra.MatrixExponent Rectangle
open Tripod Tripod.Cycle Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {K R S : Type} [Field K] {d e : R → ℕ} {g : S → ℕ}
  {A B I H C : Format} {h : Arms}
  {x y : S → ℝ} {a : R → ℝ} {E : Ends}
variable [Fintype R] [Fintype S]

abbrev placed (h : Arms) (e : R → ℕ) (A B I H : Format) (a : R → ℝ) (u v r t : ℝ) :=
  (names h e a a).join ((three A (positions h 1 1)).join
    ((three B (positions h 1 1)).join
      ((three I (positions h u v)).join (three H (positions h r t)))))

theorem location_factors (h : Arms) (A B : Format)
    (f : Cycle.Labels e → Cycle.Labels g → Cycle.Labels d) (P : Outlet K g I) (M : Outlet K g H)
    (E : Ends) (hx : Local a x f) (hy : Local a y f)
    (hp : P.At x y E.xp E.yp) (hm : M.At x y E.xm E.ym) :
    Factors ((bundle h d B a a).join (bundle h g A x y))
      (placed h e A B I H a E.xp E.yp E.xm E.ym) (location f P M) := by
  have hs := self (((names h d a a).join (three B (positions h 1 1))).join
    ((names h g x y).join (three A (positions h 1 1))))
  have ht := self (placed h e A B I H a E.xp E.yp E.xm E.ym)
  exact ((((substitute f hx hy _ _ _ ht.left hs.left.left hs.right.left).mul
    (keep _ _ ht.right.left hs.right.right)).mul
    (keep _ _ ht.right.right.left hs.left.right)).mul
    (outlet P hp _ _ ht.right.right.right.left hs.right.left)).mul
    (outlet M hm _ _ ht.right.right.right.right hs.right.left)

theorem final_factors (h : Arms) (a : R → ℝ) (φ : Maps K (Joint A B I H) C) :
    Factors (placed h e A B I H a 1 1 1 1) (bundle h e C a a) (finalMap φ) := by
  have hs := self (placed h e A B I H a 1 1 1 1)
  have ht := self ((names h e a a).join (three C (positions h 1 1)))
  unfold finalMap
  apply Factors.mul
  · exact keep_slots (p:=fun j => positions h (a j) (a j)) (q:=positions h 1 1) _ _
      ht.left hs.left
  unfold pack
  apply Factors.mul
  · apply Factors.mul
    · apply Factors.loc (positions h 1 1 0)
      intro b b' c c' hb hc
      have h₁ := seeX (ht.right _ hb)
      have h₂ := seeX (hs.right.left _ hc)
      have h₃ := seeX (hs.right.right.left _ hc)
      have h₄ := seeX (hs.right.right.right.left _ hc)
      have h₅ := seeX (hs.right.right.right.right _ hc)
      simp only [id_eq] at h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₂,h₃,h₄,h₅]
    apply Factors.loc (positions h 1 1 1)
    intro b b' c c' hb hc
    have h₁ := seeY (ht.right _ hb)
    have h₂ := seeY (hs.right.left _ hc)
    have h₃ := seeY (hs.right.right.left _ hc)
    have h₄ := seeY (hs.right.right.right.left _ hc)
    have h₅ := seeY (hs.right.right.right.right _ hc)
    simp only [id_eq] at h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,h₄,h₅]
  apply Factors.loc (positions h 1 1 2)
  intro b b' c c' hb hc
  have h₁ := seeZ (ht.right _ hb)
  have h₂ := seeZ (hs.right.left _ hc)
  have h₃ := seeZ (hs.right.right.left _ hc)
  have h₄ := seeZ (hs.right.right.right.left _ hc)
  have h₅ := seeZ (hs.right.right.right.right _ hc)
  simp only [id_eq] at h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]

variable [DecidableEq R] [DecidableEq S]

theorem middle_cost (h : Arms) (v : Prices.Atlas K Twig)
    (D : Bundle K d) (U : Bundle K g) (f : Cycle.Labels e → Cycle.Labels g → Cycle.Labels d)
    (P : Outlet K g I) (M : Outlet K g H) (E : Ends) (hx : Local a x f) (hy : Local a y f)
    (hp : P.At x y E.xp E.yp) (hm : M.At x y E.xm E.ym) :
    (placed h e U.I D.I I H a E.xp E.yp E.xm E.ym).cost v (middle D U f P M) ≤
      (bundle h d D.I a a).cost v (array D) + (bundle h g U.I x y).cost v (array U) := by
  apply le_trans _ (cost_join _ _ v (array D) (array U))
  exact (location_factors h U.I D.I f P M E hx hy hp hm).cost v (first_sum D U f P M)

theorem final_cost (h : Arms) (v : Prices.Atlas K Twig)
    (D : Bundle K d) (U : Bundle K g) (f : Cycle.Labels e → Cycle.Labels g → Cycle.Labels d)
    (P : Outlet K g I) (M : Outlet K g H)
    (merge : Coeff K U.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C)
    (a : R → ℝ) (tip : Tip merge) :
    (bundle h e C a a).cost v (array (Cycle.attach D U f P M merge)) ≤
    (placed h e U.I D.I I H a 1 1 1 1).cost v (middle D U f P M) := by
  obtain ⟨φ,hφ⟩ := tip
  exact (final_factors (e:=e) h a φ).cost v (last_sum D U f P M merge φ hφ)

end BorderRank.Net.Fan
