import BorderRank.NetHadamard
import BorderRank.NetBundle
import BorderRank.BridgeAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
open Rectangle Rectangle.Minimum Tripod Real
variable {a : Prices.Atlas K Twig}

def PriceLaw (a : Prices.Atlas K Twig) :=
  ∀ v, Positive v → Twig.label a v = Rectangle.dStar (v 0) (v 1) (v 2)

theorem cost_diag (n : ℕ) (v : Fin 3 → ℝ) :
    (three (unitTensor K n).shape (Twig.mark v)).cost a (flat (unitTensor K n)) =
      Twig.label a v * logb 2 n := by
  rw [cost_three,Bridge.diagonal,Twig.label]
  obtain ⟨D,d,_,f,hf,e⟩ := a.valid (Twig.mark v)
  rw [e,Spectral.Tensor.values,Spectral.Tensor.values,map_ofNat,map_natCast,
    div_self (log_pos (by norm_num)).ne',mul_one]
  rfl

theorem cost_at (D : Chart Twig α) (v : Fin 3 → ℝ) {n : ℕ}
    (x y z : α → Fin n) (hx : ∀ r s, D.sees (Twig.mark v 0) r s → x r = x s)
    (hy : ∀ r s, D.sees (Twig.mark v 1) r s → y r = y s)
    (hz : ∀ r s, D.sees (Twig.mark v 2) r s → z r = z s) :
    D.cost a (fun r => if x r = y r ∧ y r = z r then 1 else 0) ≤
      Twig.label a v * logb 2 n := by
  refine le_trans ?_ (cost_diag (a:=a) n v).le
  refine pull (l:=fun r => (x r, y r, z r)) ?_ (fun _ => rfl)
  intro p r s e
  change ∀ i : Fin 3, Twig.mark v i = p → _
  intro i h;subst p
  fin_cases i
  · exact hx r s e
  · exact hy r s e
  · exact hz r s e

theorem all_eq {Q : Prop} (q : S → Prop) [Decidable Q] [∀ i, Decidable (q i)] [Fintype S]
    (h : Q ↔ ∀ i, q i) (F : Type) [Field F] :
    (if Q then (1:F) else 0) = ∏ i, if q i then 1 else 0 := by
  by_cases e : Q
  · simp [e,h.mp e]
  obtain ⟨i,hi⟩ := not_forall.mp (mt h.mpr e)
  rw [ite_eq_right e]
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

end BorderRank.Net
