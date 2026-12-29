import BorderRank.NetFanoutFactors
import BorderRank.NetBundle

/-! # Applying local name substitutions and local outlet matrices -/
noncomputable section
namespace BorderRank.Net.Fan
open OAI.LinearAlgebra.MatrixExponent Rectangle
open Tripod Tripod.Cycle Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {K R S α β : Type} [Field K] {d e : R → ℕ} {g : S → ℕ}
  {I H B C : Format} {h : Arms} {A : Chart Twig α} {D : Chart Twig β}
  {x y : S → ℝ} {a : R → ℝ} {u v : ℝ}

variable [Fintype R] [Fintype S]

theorem agreeX {b c : Slots g}
    (ht : (names h g x y).sees (positions h u v 0) b c) : Agrees x u b.1 c.1 := by
  intro i hi
  exact ht (0,some i) (show positions h (x i) (y i) 0 = positions h u v 0 by simp [positions,hi])

theorem agreeY {b c : Slots g}
    (ht : (names h g x y).sees (positions h u v 1) b c) : Agrees y v b.2.1 c.2.1 := by
  intro i hi
  exact ht (1,some i) (show positions h (x i) (y i) 1 = positions h u v 1 by simp [positions,hi])

theorem agreeZ {b c : Slots g}
    (ht : (names h g x y).sees (positions h u v 2) b c) : Agrees y v b.2.2 c.2.2 := by
  intro i hi
  exact ht (2,some i) (show positions h (x i) (y i) 2 = positions h u v 2 by simp [positions,hi])

theorem outlet (P : Outlet K g I) (p : P.At x y u v)
    (out : β → Triple I) (inn : α → Slots g)
    (ht : Preserves D (three I (positions h u v)) out)
    (hs : Preserves A (names h g x y) inn) :
    Factors A D (fun b c => emit P (out b) (inn c)) := by
  unfold emit Outlet.value
  apply Factors.mul
  · apply Factors.mul
    · apply Factors.loc (positions h u v 0)
      intro b b' c c' hb hc
      rw [seeX (ht _ hb)]
      exact p.1 _ _ _ (agreeX (hs _ hc))
    apply Factors.loc (positions h u v 1)
    intro b b' c c' hb hc
    rw [seeY (ht _ hb)]
    exact p.2.1 _ _ _ (agreeY (hs _ hc))
  apply Factors.loc (positions h u v 2)
  intro b b' c c' hb hc
  rw [seeZ (ht _ hb)]
  exact p.2.2 _ _ _ (agreeZ (hs _ hc))

theorem substitute (f : Cycle.Labels e → Cycle.Labels g → Cycle.Labels d)
    (hx : Local a x f) (hy : Local a y f) (out : β → Slots e) (left : α → Slots d)
    (right : α → Slots g)
    (ht : Preserves D (names h e a a) out)
    (hl : Preserves A (names h d a a) left)
    (hr : Preserves A (names h g x y) right) :
    Factors A D (fun b c => (point (apply3 f (out b) (right c)) (left c):K)) := by
  simp only [point3,point_names,apply3]
  apply Factors.mul
  · apply Factors.mul
    · apply Factors.prod
      intro i
      apply Factors.loc (positions h (a i) (a i) 0)
      intro b b' c c' hb hc
      exact congrArg₂ point (hx _ _ _ _ _ (agreeX (ht _ hb) i rfl) (agreeX (hr _ hc)))
        (agreeX (hl _ hc) i rfl)
    apply Factors.prod
    intro i
    apply Factors.loc (positions h (a i) (a i) 1)
    intro b b' c c' hb hc
    exact congrArg₂ point (hy _ _ _ _ _ (agreeY (ht _ hb) i rfl) (agreeY (hr _ hc)))
      (agreeY (hl _ hc) i rfl)
  apply Factors.prod
  intro i
  apply Factors.loc (positions h (a i) (a i) 2)
  intro b b' c c' hb hc
  exact congrArg₂ point (hy _ _ _ _ _ (agreeZ (ht _ hb) i rfl) (agreeZ (hr _ hc)))
    (agreeZ (hl _ hc) i rfl)

end BorderRank.Net.Fan
