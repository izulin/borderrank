import BorderRank.NetSource
import BorderRank.NetSelect

/-! At one common fraction the exposed names and the outputs on
each arm are the two projections of a single ordinary tensor leg. -/
noncomputable section
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Real Tripod Tripod.Cycle
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K R : Type} [Field K] [Fintype R] [DecidableEq R] {l : ℕ}

theorem unpack (h : Arms) (v : Prices.Atlas K Twig) (D : Table K R l) (a : ℝ) :
    ((names h (fun _ : R => l) (fun _ => a) (fun _ => a)).join
       (three D.I (positions h a a))).cost v (array D) ≤
      (three (fold D).shape (positions h a a)).cost v (flat (fold D)) := by
  let m (t : Slots (fun _ : R => l) × Triple D.I) : Triple (fold D).shape :=
    ((t.1.1,t.2.1),(t.1.2.1,t.2.2.1),(t.1.2.2,t.2.2.2))
  refine pull (l:=m) ?_ (fun _ => rfl)
  intro p x y e i u
  obtain ⟨b,c⟩ := (Chart.visible ..).mp e
  change positions h a a i = p at u
  subst p
  change Fin 3 at i
  fin_cases i
  · exact Prod.ext (funext fun j => see0 b j rfl) (seeX c)
  · exact Prod.ext (funext fun j => see1 b j rfl) (seeY c)
  · exact Prod.ext (funext fun j => see2 b j rfl) (seeZ c)

theorem coalesce (h : Arms) (v : Prices.Atlas K Twig) (hom : Twig.Homogeneous v)
    (s : Spectrum K)
    (match' : ∀ T, logb 2 (max 1 (s.f T)) = v.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T))
    {R : Type} [Fintype R] [DecidableEq R] {l : ℕ} (D : Table K R l)
    (a : ℝ) (pa : 0 < a) (ha : a ≤ 1) :
    (bundle h (fun _ : R => l) D.I (fun _ => a) (fun _ => a)).cost v (array D) ≤
      a*logb 2 (max 1 (s.f (fold D))) + (1-a)*formatPrice h D.I := by
  by_cases ne : Nonempty (Triple D.I)
  · have c := unpack h v D a
    have scale : positions h a a = Twig.dilate a ∘ Twig.mark (Bridge.marks h) := by
      funext i; simp [positions,Twig.mark,Twig.dilate,mul_comm]
    rw [cost_three,scale,hom _ _ pa,← match',← scale] at c
    refine (deliver_right h v _ _ _ _ _ pa ha pa ha).trans ?_
    exact add_le_add c (deliver_full h a ne).le
  rw [empty_format h ne,mul_zero,add_zero]
  refine le_trans ?_ (mul_nonneg pa.le (logb_nonneg (by norm_num) (le_max_left _ _)))
  refine le_trans ?_ (cost_one v Twig.origin (fun _ : Unit => (0:K))).le
  exact pull (l:=fun _ => ()) (fun _ _ _ _ _ _ => rfl) (fun t => (ne ⟨t.2⟩).elim)

end BorderRank.Net
