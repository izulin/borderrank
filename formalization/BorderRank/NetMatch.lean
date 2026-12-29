import BorderRank.NetLabels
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

omit [Fintype S] [DecidableEq S] in
theorem match_iff (l : ℕ) (p : Equiv.Perm S) (x y z : Words S l) :
    y = permute l p x ∧ z = y ↔ ∀ i, x i = y (p i) ∧ y (p i) = z (p i) := by
  have e (i : S) : permute l p x (p i) = x i := by
    change x (p.symm (p i)) = _
    rw [p.symm_apply_apply]
  constructor
  · rintro ⟨rfl,rfl⟩ i
    exact ⟨(e i).symm,rfl⟩
  · intro u
    constructor <;> funext i <;> obtain ⟨i,rfl⟩ := p.surjective i
    · exact (u i).1.symm.trans (e i).symm
    · exact (u i).2.symm

def matchValue (K : Type) [Field K] (l : ℕ) (p : Equiv.Perm S) (t : Three (Words S l)) :=
  if t.2.1 = permute l p t.1 ∧ t.2.2 = t.2.1 then (1:K) else 0

theorem cost_match (h : Arms) (law : PriceLaw a) (l : ℕ) (p : Equiv.Perm S)
    (x y : S → ℝ) (hx : Inside x) (hy : Inside y) :
    (names h (fun _ => l) x y).cost a (matchValue K l p) ≤
      ∑ i, l * G (h.X*x i) (h.Y*y (p i)) (h.Z*y (p i)) := by
  let A := names h (fun _ => l) x y
  let f (i : S) (t : Three (Words S l)) :=
    if t.1 i = t.2.1 (p i) ∧ t.2.1 (p i) = t.2.2 (p i) then (1:K) else 0
  have e : matchValue K l p = fun t => ∏ i, f i t := by
    funext t
    exact all_eq _ (match_iff l p t.1 t.2.1 t.2.2) K
  rw [e]
  refine (cost_prod A a f).trans (sum_le_sum fun i _ => ?_)
  let v : Fin 3 → ℝ := ![h.X*x i,h.Y*y (p i),h.Z*y (p i)]
  have hv : Positive v := by
    intro j; fin_cases j
    · exact mul_pos h.Xpos (hx i).1
    · exact mul_pos h.Ypos (hy (p i)).1
    · exact mul_pos h.Zpos (hy (p i)).1
  refine (cost_at A v (n:=2^l) (fun t => t.1 i) (fun t => t.2.1 (p i))
    (fun t => t.2.2 (p i)) (fun _ _ e => see0 e i rfl)
    (fun _ _ e => see1 e (p i) rfl) (fun _ _ e => see2 e (p i) rfl) (a:=a)).trans ?_
  rw [law _ hv, Bridge.price_formula (hv 0) (hv 1) (hv 2),log_size,mul_comm]
  exact le_rfl

end BorderRank.Net
