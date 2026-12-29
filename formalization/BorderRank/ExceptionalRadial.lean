import BorderRank.ExceptionalTaylor

/-! Exact formula for the two-dimensional Gaussian. The spatial
increments and the time step are tiny on the smoothing scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

def radius2 (m x : Pt) := dx true m x ^ 2 + dx false m x ^ 2

theorem radius_nn (m x : Pt) : 0 ≤ radius2 m x := by unfold radius2; positivity

theorem radial_form (hs : 0 < s) (m x : Pt) :
    G s m x = exp (-radius2 m x/(2*s))/(s*norming^2) := by
  unfold Gauss.G bell base radius2
  rw [div_mul_div_comm,← exp_add,← sq,mul_pow,sq_sqrt hs.le]
  simp only [dx,X,ite_true,Bool.false_eq_true,ite_false]
  congr 2
  ring

theorem broad_peak (hs : 0 < s) (m x : Pt) :
    norming^2 * G s m x ≤ 1/s := by
  rw [radial_form hs,← mul_div_assoc,div_le_div_iff₀ (by have := norming_pos; positivity) hs]
  have y : exp (-radius2 m x/(2*s)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (radius_nn _ _)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right y (show 0 ≤ s*norming^2 by positivity)]

theorem step_half (h : Large k) (hs : smooth k ≤ s) : 2*span k ≤ s :=
  (mul_le_mul_of_nonneg_left h.span_high (by norm_num : (0:ℝ) ≤ 2)).trans
    ((pmul h.big (by norm_num) (by decide : 30 < 6400)).trans hs)

theorem step_time (h : Large k) (hs : smooth k ≤ s) : 0 < s-span k :=
  by linarith only [step_half h hs,span_pos k]

theorem jump (h : Large k) (l : ‖y-x‖ ≤ poly k*span k) (i : Bool) :
    |dx i x y| ≤ poly k^31 := by
  apply (change_coord l i).trans
  exact (mul_le_mul_of_nonneg_left h.span_high (poly_pos _).le).trans_eq (pow_succ' _ _).symm

theorem jump_sq (h : Large k) (l : ‖y-x‖ ≤ poly k*span k) :
    radius2 x y ≤ poly k^63 := by
  have a (i) := pow_le_pow_left₀ (abs_nonneg _) (jump h l i) 2
  simp only [sq_abs,← pow_mul] at a
  unfold radius2
  linarith only [a true,a false,pmul h.big (by norm_num : (2:ℝ)≤10^40) (by decide : 31*2 < 63)]

theorem radius_compare (m x y : Pt) :
    3*radius2 m x ≤ 4*radius2 m y + 12*radius2 x y := by
  have a (i) : 3*dx i m x^2 ≤ 4*dx i m y^2 + 12*dx i x y^2 := by
    unfold dx
    linarith only [sq_nonneg (X i x-X i m+4*(X i y-X i x))]
  unfold radius2
  linarith only [a true,a false]

end BorderRank.Exceptional.Line
