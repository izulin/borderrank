import BorderRank.NetHadamard
import BorderRank.NetBundle
import BorderRank.NetFanoutFactors

/-! Closing a bundle by identifying the three copies of every exposed label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Real Finset Tripod Tripod.Cycle
open scoped Classical
variable {K R : Type} [Field K] [Fintype R] [DecidableEq R] {d : R → ℕ}

theorem close (h : Arms) (v : Prices.Atlas K Twig) (s : Spectrum K)
    (match' : ∀ T, logb 2 (max 1 (s.f T)) = v.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T))
    (D : Bundle K d) (x : R → ℝ)
    (cost : (names h d x x).cost v
      (fun t => if t.1=t.2.1 ∧ t.2.1=t.2.2 then 1 else 0) ≤ affine d x) :
    logb 2 (max 1 (s.f (Cycle.close D))) ≤ (bundle h d D.I x x).cost v (array D) + affine d x := by
  let p := positions h 1 1
  let A := names h d x x
  let B := three D.I p
  let diag : Slots d → K := fun t => if t.1=t.2.1 ∧ t.2.1=t.2.2 then 1 else 0
  have hd : (A.join B).cost v (diag ∘ Prod.fst) ≤ affine d x := by
    refine le_trans ?_ cost
    exact pull (l:=Prod.fst) (fun _ _ _ e => ((A.visible B).mp e).1) (fun _ => rfl)
  have drop : Factors (A.join B) B (fun i j => (point i j.2 : K)) :=
    Fan.keep id Prod.snd (Fan.self B) ((Fan.self (A.join B)).right)
  have ep : Twig.mark (Bridge.marks h) = p := by funext i;simp [p,positions,Twig.mark]
  rw [match',ep,← cost_three]
  refine (drop.cost v ?_).trans ((cost_multiply (A.join B) v (array D) (diag ∘ Prod.fst)).trans
    (add_le_add le_rfl hd))
  intro i
  rw [Fintype.sum_prod_type]
  simp only [point_sum,Function.comp_apply]
  simp [Fintype.sum_prod_type,flat,Cycle.close,array,diag,ite_and,mul_ite]

end BorderRank.Net
