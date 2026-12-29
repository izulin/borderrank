import BorderRank.ExceptionalRadial

/-! Outside the Taylor region, charge both the mass after a phase
and the first derivative to a much wider Gaussian. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

theorem far_ratio (h : Large k) (hs : smooth k ≤ s) (n : ¬ Close k s m x) :
    10^6*poly k ≤ radius2 m x/s := by
  rw [le_div_iff₀ (positive hs)]
  have e := mul_le_mul_of_nonneg_right (show 10^6 ≤ poly k by linarith [h.big]) (poly_pos k).le
  exact (mul_le_mul_of_nonneg_right (e.trans_eq (sq _).symm) (positive hs).le).trans
    (not_le.mp n).le

theorem far (h : Large k) (hs : smooth k ≤ s) (l : ‖y-x‖ ≤ poly k*span k) (n : ¬Close k s m x) :
    G (s-span k) m y ≤ exp (-(1000*poly k))*G (2*s) m x := by
  have p := positive hs
  have t := step_time h hs
  have z := norming_pos
  have a₀ : radius2 x y ≤ s := (jump_sq h l).trans ((pmono _ (by decide : 63 ≤ 6400)).trans hs)
  have e₀ := (le_div_iff₀ p).mp (far_ratio h hs n)
  have e₁ : -radius2 m y/(2*(s-span k)) ≤ -radius2 m y/(2*s) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (radius_nn _ _) (by positivity)
      (by linarith [span_pos k])
  have e₂ : -radius2 m y/(2*s) + 4 ≤ -(1000*poly k)+ -radius2 m x/(2*(2*s)) := by
    field_simp
    linarith only [e₀,a₀,radius_compare m x y,le_mul_of_one_le_left p.le (poly_ge k),p]
  have e := exp_le_exp.mpr ((add_le_add_left e₁ 4).trans e₂)
  rw [exp_add,exp_add] at e
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp 4) (exp_pos (-radius2 m y/(2*(s-span k)))).le
  rw [radial_form t,radial_form (by positivity),← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have u := mul_le_mul_of_nonneg_right
    (by linarith only [step_half h hs,span_pos k] : 2*s ≤ (4+1)*(s-span k))
    (show 0 ≤ exp (-radius2 m y/(2*(s-span k)))*norming^2 by positivity)
  linarith only [u,mul_le_mul_of_nonneg_right (a.trans e)
    (show 0 ≤ (s-span k)*norming^2 by positivity)]

theorem distant (h : Large k) (hs : smooth k ≤ s) (n : ¬Close k s m x) (i : Bool) :
    G s m x + |G1 i s m x| ≤ exp (-(1000*poly k))*G (2*s) m x := by
  have p := positive hs
  have y := norming_pos
  have v := far_ratio h hs n
  have a : |dx i m x| ≤ radius2 m x + s := by
    have q := (smooth_one _).trans hs
    have w : dx i m x^2 ≤ radius2 m x := by
      unfold radius2
      cases i <;>linarith only [sq_nonneg (dx true m x),sq_nonneg (dx false m x)]
    rw [abs_le]
    constructor <;>linarith only [w,q,sq_nonneg (dx i m x+1),sq_nonneg (dx i m x-1),
      radius_nn m x]
  have b : 1+|Gauss.drift i s m x| ≤ 16*exp (radius2 m x/s/8) := by
    rw [Gauss.drift,abs_div,abs_neg,abs_of_pos p]
    have j := div_le_div_of_nonneg_right a p.le
    rw [add_div,div_self p.ne'] at j
    linarith only [j,add_one_le_exp (radius2 m x/s/8),v,poly_pos k]
  rw [G1,abs_mul,abs_of_pos (G_pos p m x),← one_add_mul]
  apply (mul_le_mul_of_nonneg_right b (G_pos p _ _).le).trans
  rw [radial_form p,radial_form (by positivity),← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (16:ℝ),← exp_add,← exp_add]
  have e : 32*exp (radius2 m x/s/8 + -radius2 m x/(2*s)) ≤
      exp (-(1000*poly k) + -radius2 m x/(2*(2*s))) := by
    apply (mul_le_mul_of_nonneg_right (show (32:ℝ) ≤ exp 32 by linarith [add_one_le_exp 32])
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    simp only [div_eq_mul_inv,mul_inv_rev] at v ⊢
    linarith only [v,poly_ge k]
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ s*norming^2 by positivity)]

end BorderRank.Exceptional.Line
