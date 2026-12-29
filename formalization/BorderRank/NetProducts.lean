import BorderRank.NetHadamard
import BorderRank.NetBundle

/-! Each replica reads its labels and its three outputs independently. -/
noncomputable section
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Tripod Tripod.Cycle Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {K P α β R C : Type} [Field K]

theorem products (h : Arms) (v : Prices.Atlas K Twig)
    {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {d : R → ℕ} (D : Bundle K d) (x y : R × C → ℝ) (_ : Inside x) (_ : Inside y) :
    (bundle h (fun i : R × C => d i.1) (replicate D C).I x y).cost v
      (array (replicate D C)) ≤
      ∑ a : C, (bundle h d D.I (fun r => x (r,a)) (fun r => y (r,a))).cost v (array D) := by
  let l (a : C) (t : Slots (fun i : R × C => d i.1) × Triple (replicate D C).I) :
      Slots d × Triple D.I :=
    ((fun r => t.1.1 (r,a),fun r => t.1.2.1 (r,a),fun r => t.1.2.2 (r,a)),
      t.2.1 a,t.2.2.1 a,t.2.2.2 a)
  refine le_trans (cost_prod (bundle h (fun i : R × C => d i.1) (replicate D C).I x y) v
    (fun a t => array D (l a t))) (sum_le_sum ?_)
  intro a _
  refine pull (l:=l a) ?_ (fun _ => rfl)
  intro p u w hw
  obtain ⟨r,s⟩ := (Chart.visible _ _).mp hw
  apply (Chart.visible _ _).mpr
  constructor
  · rintro ⟨i,_|j⟩ hi
    · exact Subsingleton.elim (α:=Unit) _ _
    fin_cases i
    · exact see0 r (j,a) hi
    · exact see1 r (j,a) hi
    · exact see2 r (j,a) hi
  intro i ei
  change positions h 1 1 i = p at ei
  subst p
  change Fin 3 at i
  fin_cases i
  · exact congrFun (seeX s) a
  · exact congrFun (seeY s) a
  · exact congrFun (seeZ s) a

end BorderRank.Net
