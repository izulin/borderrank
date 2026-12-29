import BorderRank.NetFanoutCost
import BorderRank.NetDelivery

/-! # The composition law for a placed bundle -/
noncomputable section
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Tripod Tripod.Cycle
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {K : Type} [Field K]

theorem compose (h : Arms) (v : Prices.Atlas K Twig)
    {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {d e : R → ℕ} {g : S → ℕ} (D : Bundle K d) (U : Bundle K g)
    (f : Cycle.Labels e → Cycle.Labels g → Cycle.Labels d) {I H C : Format}
    (P : Outlet K g I) (M : Outlet K g H)
    (merge : Coeff K U.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C)
    (a : R → ℝ) (x y : S → ℝ) (E : Ends) (_ : Inside a) (_ : Inside x) (_ : Inside y)
    (h₁ : 0 < E.xp) (h₂ : E.xp ≤ 1) (h₃ : 0 < E.yp) (h₄ : E.yp ≤ 1)
    (h₅ : 0 < E.xm) (h₆ : E.xm ≤ 1) (h₇ : 0 < E.ym) (h₈ : E.ym ≤ 1)
    (tip : Tip merge) (hx : Local a x f) (hy : Local a y f)
    (hp : P.At x y E.xp E.yp) (hm : M.At x y E.xm E.ym) :
    (bundle h e C a a).cost v (array (Cycle.attach D U f P M merge)) ≤
      (bundle h d D.I a a).cost v (array D) + (bundle h g U.I x y).cost v (array U) +
        deliver h I E.xp E.yp + deliver h H E.xm E.ym := by
  refine (Fan.final_cost h v D U f P M merge a tip).trans ?_
  refine (deliver_pair h v (names h e a a) U.I D.I I H E
    (Fan.middle D U f P M) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).trans ?_
  exact add_le_add (add_le_add (Fan.middle_cost h v D U f P M E hx hy hp hm) le_rfl) le_rfl

end BorderRank.Net
