import BorderRank.NetDiagonalCost
import BorderRank.NetControl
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
open Tripod.Cycle
variable [Fintype S] [DecidableEq S]

theorem cost_all (d : S → ℕ) (v : S → Fin 3 → ℝ) (p : Fin 3 → Twig) :
    (labelAt (fun i => Fin (d i)) (fun i => Twig.mark (v i)) p).cost a
      (fun t => if t.1=t.2.1 ∧ t.2.1=t.2.2 then 1 else 0) ≤
      ∑ i, Twig.label a (v i) * logb 2 (d i) := by
  let A := labelAt (fun i => Fin (d i)) (fun i => Twig.mark (v i)) p
  let f (i : S) (t : Three (∀ j, Fin (d j))) : K :=
    if t.1 i=t.2.1 i ∧ t.2.1 i=t.2.2 i then 1 else 0
  have e (t : Three (∀ j, Fin (d j))) :
      (if t.1=t.2.1 ∧ t.2.1=t.2.2 then (1:K) else 0) = ∏ i, f i t := by
    apply all_eq (fun i => t.1 i=t.2.1 i ∧ t.2.1 i=t.2.2 i)
    exact ⟨fun u i => ⟨congrFun u.1 i,congrFun u.2 i⟩,
      fun u => ⟨funext (fun i => (u i).1),funext (fun i => (u i).2)⟩⟩
  simp_rw [e]
  refine (cost_prod A a f).trans (sum_le_sum fun i _ => ?_)
  exact cost_at A (v i) (fun t => t.1 i) (fun t => t.2.1 i) (fun t => t.2.2 i)
    (fun _ _ h => see0 h i rfl) (fun _ _ h => see1 h i rfl) (fun _ _ h => see2 h i rfl)

theorem cost_label (h : Arms) (law : PriceLaw a) (R : ℕ) (_ : 0 < R)
    (x : S → Fin 3 → ℝ) (hx : ∀ i, Positive (x i)) :
    (Bus.source h x R).cost a (Bus.diag K) ≤
      ∑ i, G (x i 0) (x i 1) (x i 2)*logb 2 R := by
  refine (cost_all (a:=a) (fun _ => R) x (Twig.mark (Bridge.marks h))).trans ?_
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [law _ (hx i), Bridge.price_formula (hx i 0) (hx i 1) (hx i 2)]

theorem log_size (l : ℕ) : logb 2 ((2^l:ℕ) : ℝ) = l := by
  rw [Nat.cast_pow,Nat.cast_ofNat,logb_pow,logb,div_self (log_pos (by norm_num)).ne',mul_one]

theorem cost_names (h : Arms) (law : PriceLaw a) (hom : Twig.Homogeneous a)
    (d : S → ℕ) (x : S → ℝ) (hx : Inside x) :
    (names h d x x).cost a (fun t => if t.1=t.2.1 ∧ t.2.1=t.2.2 then 1 else 0) ≤
      affine d x := by
  let v (i : S) (j : Fin 3) := Bridge.marks h j * x i
  have e (i : S) : positions h (x i) (x i) = Twig.mark (v i) := by
    funext j;simp [positions,Twig.mark,v]
  unfold names
  simp_rw [e]
  refine (cost_all _ _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  have eq : Twig.mark (v i) = Twig.dilate (x i) ∘ Twig.mark (Bridge.marks h) := by
    funext j;simp [Twig.mark,Twig.dilate,v,mul_comm]
  have unit : Twig.label a (Bridge.marks h) = 1 :=
    (law _ (Bridge.marks_pos h)).trans ((Bridge.price_formula h.Xpos h.Ypos h.Zpos).trans h.unit)
  unfold Twig.label at unit ⊢
  rw [eq,hom _ _ (hx i).1,unit,log_size,mul_one,mul_comm]

end BorderRank.Net
