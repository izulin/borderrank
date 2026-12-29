import BorderRank.ExceptionalRemainder
import BorderRank.ExceptionalSmall

/-! Pointwise comparison within the Taylor region. The centering
term cancels the derivative in time. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

theorem quadratic_eq (k : ℕ) (s : ℝ) (m x y : Pt) :
    quadratic k s m x y = adjust k s m x y + span k/s + linear s m x y ^ 2/2 := by
  simp only [quadratic,linear,Fintype.sum_bool,Hess,adjust,radius2,Gauss.drift,ite_true,
    Bool.false_eq_true, Bool.true_eq_false, ite_false]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem exponent_step (h : Large k) (hs : smooth k ≤ s) (m x y : Pt) :
    -radius2 m y/(2*(s-span k)) = -radius2 m x/(2*s) +
      (linear s m x y+adjust k s m x y)/(1-span k/s) := by
  have p := positive hs
  have q := step_time h hs
  rw [show 1-span k/s=(s-span k)/s by field_simp]
  simp only [radius2,linear,Fintype.sum_bool,Gauss.drift,adjust,dx]
  field_simp
  ring

theorem exact_step (h : Large k) (hs : smooth k ≤ s) (m x y : Pt) :
    G (s-span k) m y =
      G s m x * (exp ((linear s m x y+adjust k s m x y)/(1-span k/s))/(1-span k/s)) := by
  have p := positive hs
  have q := step_time h hs
  have z := norming_pos
  rw [radial_form q,radial_form p,exponent_step h hs,exp_add,show 1-span k/s=(s-span k)/s by field_simp]
  field_simp

theorem small_linear (h : Large k) (hs : smooth k ≤ s) (l : ‖y-x‖ ≤ poly k*span k)
    (c : Close k s m x) : |linear s m x y| ≤ unitStep k s := by
  have b := poly_pos k
  have p := positive hs
  have t (i) : |Gauss.drift i s m x * dx i x y| ≤ poly k^32/√s := by
    rw [abs_mul]
    apply (mul_le_mul (slope_le hs c i) (jump h l i) (abs_nonneg _) (by positivity)).trans_eq
    rw [div_mul_eq_mul_div,pow_succ' (poly k) 31]
  rw [linear,Fintype.sum_bool]
  refine (abs_add_le _ _).trans ((add_le_add (t _) (t _)).trans ?_)
  rw [← add_div,← two_mul,unitStep]
  exact div_le_div_of_nonneg_right (pmul h.big (by norm_num) (by decide)) (sqrt_nonneg _)

theorem small_adjust (h : Large k) (hs : smooth k ≤ s) (l : ‖y-x‖ ≤ poly k*span k)
    (c : Close k s m x) : |adjust k s m x y| ≤ unitStep k s^2 := by
  have b := poly_pos k
  have p := positive hs
  have t : radius2 m x / s ≤ poly k^2 := (div_le_iff₀ p).mpr c
  have r := div_nonneg (radius_nn m x) p.le
  have a := mul_le_mul h.span_high t r (pow_pos b _).le
  rw [← pow_add] at a
  have := radius_nn x y
  have := span_pos k
  rw [unit_sq hs,adjust,abs_div,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) p,show poly k^200*(2*s) = 2*poly k^200*s by ring]
  apply mul_le_mul_of_nonneg_right _ p.le
  rw [two_mul]
  exact add_le_add ((jump_sq h l).trans (pmono k (by decide))) (a.trans (pmono k (by decide)))

theorem taylor (h : Large k) (hs : smooth k ≤ s) (l : ‖y-x‖ ≤ poly k*span k)
    (c : Close k s m x) :
    |G (s-span k) m y - G s m x * (1+linear s m x y+quadratic k s m x y)| ≤
      G s m x * (1/(poly k^100*s)) := by
  have p := positive hs
  have v : 0 ≤ unitStep k s := by unfold unitStep;have := poly_pos k;positivity
  have u : span k/s ≤ unitStep k s^2 := by
    rw [unit_sq hs]
    exact div_le_div_of_nonneg_right (h.span_high.trans (pmono _ (by decide))) p.le
  rw [exact_step h hs,← mul_sub,abs_mul,abs_of_pos (G_pos p _ _),quadratic_eq]
  apply mul_le_mul_of_nonneg_left _ (G_pos p _ _).le
  exact (remainder v (unit_small h hs) (small_linear h hs l c) (small_adjust h hs l c)
    (div_nonneg (span_pos _).le p.le) u).trans (cube_small h hs)
end BorderRank.Exceptional.Line
