import BorderRank.NetSum
import BorderRank.NetDiagonal

/-! # Superposition of bundles without any charge per site -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real Finset Tripod Tripod.Cycle
open Rectangle (Twig)
open scoped Classical
variable {K R C : Type} [Field K] [Fintype R] {d : R → ℕ} [Fintype C] [Nonempty C]

theorem radius_le (h : Arms) (i : Fin 3) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (positions h x y i).radius ≤ Bridge.marks h (positions h x y i).arm :=
  max_le (mul_le_of_le_one_right (Bridge.marks_pos _ _).le (by split <;> assumption))
    (Bridge.marks_pos _ _).le

theorem sum_bound (h : Arms) (a : Prices.Atlas K Twig)
    (D : Bundle K d) (f : C → Cycle.Labels d → Cycle.Labels d → Cycle.Labels d → Coeff K D.I)
    (x y : R → ℝ) (b : ℝ) (hx : Inside x) (hy : Inside y) (e : Total D f)
    (le : ∀ i, (bundle h d D.I x y).cost a (array (Bundle.mk D.I (f i))) ≤ b) :
    (bundle h d D.I x y).cost a (array D) ≤ (h.X+h.Y+h.Z)*logb 2 (Fintype.card C) + b := by
  let B := bundle h d D.I x y
  let _ : Nontrivial B.I := Prices.Atlas.sum_nontrivial (Fin 3 × Option R) (Fin 3)
  have near (i : B.I) : (B.pos i).radius ≤ Bridge.marks h (B.pos i).arm := by
    change (Fin 3 × Option R) ⊕ Fin 3 at i
    rcases i with ⟨i,_|j⟩|i
    · exact radius_le h i (x:=1) (y:=1) le_rfl le_rfl
    · exact radius_le h i (hx j).2 (hy j).2
    exact radius_le h i (x:=1) (y:=1) le_rfl le_rfl
  apply (B.price_sum a (array D) (fun i => array (Bundle.mk D.I (f i))) b
    (fun z => e _ _ _ _ _ _) le).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (diagonal h a B.pos near)
    (logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α:=C)))) le_rfl

end BorderRank.Net
