import BorderRank.NetMatch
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

theorem local_cost (D : Chart P β) [PseudoMetricSpace P] (v : Prices.Atlas K P)
    (p : P) [Fintype α] (x : β → α) (f : α → K)
    (hx : ∀ i j, D.sees p i j → x i = x j) :
    D.cost v (fun i => f (x i)) ≤ 0 := by
  refine le_trans ?_ (cost_one v p f).le
  refine pull (l:=x) ?_ (fun _ => rfl)
  intro q i j e k he
  change p = q at he
  subst q
  exact hx _ _ e

theorem pure_cost (a : Prices.Atlas K Twig) {I : Format}
    (i : I.X) (j : I.Y) (k : I.Z) (p : Fin 3 → Twig) :
    (three I p).cost a (fun t => point i t.1 * point j t.2.1 * point k t.2.2) ≤ 0 := by
  let D := three I p
  have x := local_cost D a (p 0) Prod.fst (point i) (fun _ _ => seeX)
  have y := local_cost D a (p 1) (fun t => t.2.1) (point j) (fun _ _ => seeY)
  have z := local_cost D a (p 2) (fun t => t.2.2) (point k) (fun _ _ => seeZ)
  apply le_trans (cost_multiply ..)
  exact add_nonpos ((cost_multiply ..).trans (add_nonpos x y)) z

theorem wires (h : Arms) (law : PriceLaw a) [Fintype S] [DecidableEq S]
    (l : ℕ) (p : Equiv.Perm S) {I : Format}
    (i : I.X) (j : I.Y) (k : I.Z) (x y : S → ℝ) (hx : Inside x) (hy : Inside y) :
    (bundle h (fun _ => l) I x y).cost a (array (matchArray K l p (I:=I) i j k)) ≤
      ∑ r, l * G (h.X*x r) (h.Y*y (p r)) (h.Z*y (p r)) := by
  let f (t : Triple I) : K := point i t.1 * point j t.2.1 * point k t.2.2
  have e : array (matchArray K l p (I:=I) i j k) = pair (matchValue K l p) f := by
    funext t
    simp [array,matchArray,pair,matchValue,f,ite_mul]
  rw [e]
  exact (cost_join ..).trans (add_le_of_le_of_nonpos (cost_match h law l p x y hx hy)
    (pure_cost a (I:=I) i j k _))

end BorderRank.Net
