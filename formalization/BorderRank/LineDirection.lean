import BorderRank.LineScale
import BorderRank.LineCross
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
def lin (r : Bool → ℝ) (X Y : Pt) := ∑ i, r i*dx i X Y
def vel (u : Mix ℕ) (k : ℕ) (P : Pt) (i : Bool) := Gauss.X i (velocity u k P)
def gradK (s : ℝ) (m X : Pt) (i : Bool) := Gauss.drift i s m X

theorem lin_le {r : Bool → ℝ} (h : Large k) (hv : 0 ≤ v)
    (b : ∀ i, |r i| ≤ poly k*v) (l : ‖Y-X‖ ≤ poly k*span k) :
    |lin r X Y| ≤ poly k^50*v := by
  have p := poly_pos k
  have e (i) : |r i*dx i X Y| ≤ poly k^32*v := by
    rw [abs_mul]
    exact (mul_le_mul (b i) (jump h l i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [lin,Fintype.sum_bool]
  apply (abs_add_le _ _).trans
  linarith only [e true,e false,mul_le_mul_of_nonneg_right
    (pmul h.big (by norm_num : (2:ℝ) ≤ 10^40) (by decide : 32 < 50)) hv]

namespace Lens
variable (a : Lens k u X s v)
include a
theorem cap : v ≤ 1/poly k^3190 := by
  have h := (le_abs_self _).trans a.small.abs
  change v ≤ poly k ^ (-(3190:ℕ):ℤ) at h
  rwa [zpow_neg,zpow_natCast,← one_div] at h

theorem tol : poly k*(‖velocity u k X‖+span k*‖velocity u k X‖^2+eps k) ≤ poly k^4*v := by
  have t : a.q.B v 1 ‖velocity u k X‖ := by
    rw [Scale.B,Scale.first,abs_of_nonneg (norm_nonneg _)]
    exact a.speed
  have d : a.q.O 30 (span k) :=
    B.of_pos (span_pos _).le (by simpa [Scale.p,q] using a.toLarge.span_high)
  have e : a.q.B v (-3180) (eps k) := by
    apply (((B.self a.pos.le).right a.small).up (j:=-3180)).dom
    rw [abs_of_pos (eps_pos _),abs_of_pos (mul_pos a.pos a.pos),← sq]
    exact a.eps_bound
  have z := t.sum ((d.left (t.right (t.erase a.small))).sum e)
  have y : a.q.B v 4 (poly k*(‖velocity u k X‖+span k*‖velocity u k X‖^2+eps k)) :=
    ((B.pwr a.q 1).left z).up.eq (by rw [Scale.first];unfold q;dsimp;ring)
  simpa [Scale.p,q] using (le_abs_self _).trans y.le
end Lens
end BorderRank.Exceptional.Line
