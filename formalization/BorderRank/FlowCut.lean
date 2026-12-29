import BorderRank.FlowDivision
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat.Scale
open Heat (Scale Jet Kick)
variable {s : Scale} {d : Data} {r a k L c M b w g f p : ℝ}

variable {x y t J v : ℝ}

theorem cut (h : 1 ≤ x) (y : ℝ) :
    Calendar.χ x + (y-y^2)/x^2 ≤ Calendar.χ (x+y) := by
  unfold Calendar.χ
  rw [ite_eq_left h]
  have p : 0 < x := by linarith
  split
  next e =>
    have a : 0 < x+y := by linarith
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr e)]
  next e =>
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ x-y by linarith)
      (show 0 ≤ 1-(x+y) by linarith)]

def reward (s : Scale) (k J t : ℝ) := J+t-(1/10^10)*J^2-s.p 100*k
theorem improve (hx : 1 ≤ x) (hk : s.O (-6399) k) (h : s.B k 60 (v-J-t))
    (a : s.B k 1710 (v-J)) :
    Calendar.χ x + reward s k J t/(10^20*x^2) ≤ Calendar.χ (x+v/10^20) := by
  refine le_trans (add_le_add le_rfl ?_) (cut hx (v/10^20))
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have i : s.B k 0 ((v-J)^2) := (a.right (a.erase hk)).up.eq (by ring)
  have m : s.B k 100 (-(v-J-t)+(v-J)^2) := h.neg.add i
  unfold reward
  nlinarith only [(le_abs_self _).trans m.le,sq_nonneg (v-2*J),sq_nonneg J,sq_nonneg (v-J)]

theorem value_step {l : Calendar} {n m : ℕ} (z : Region s l r n)
    (h : 0 < l.M m x 0) :
    l.value m x (a+(M+b))-l.value n r a =
      shifted (l.data n r) a M b (l.M m x 0 / l.M n r 0)
        (l.e m x / l.M n r 0) (l.P m 0 m x / l.M n r 0) := by
  have q := z.Mp 0
  unfold Calendar.value shifted
  rw [log_div h.ne' q.ne']
  simp only [Data.B,Jet.plus,Jet.mul,Calendar.data,Calendar.ej0,Calendar.pJet]
  field_simp
  ring
end BorderRank.Tripod.Capped.Rect.HeatFlow
