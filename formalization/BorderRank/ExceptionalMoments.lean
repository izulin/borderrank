import BorderRank.ExceptionalTrace

/-! # Kernel inequality for an actual finite phase -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod.Capped Real Steering
variable {z d y : Triple} {as : List Move} {p h ε t : ℝ}

namespace Regular
variable (f : Regular p z)
include f

theorem nonneg (y : Triple) : 0 ≤ radial z y := by
  unfold radial
  have := f.pos 0
  have := f.pos 1
  have := f.pos 2
  positivity

theorem radial_upper (y : Triple) : radial z y ≤ p*‖y‖^2 := by
  have u (i : Fin 3) : y i^2/z i ≤ p*‖y‖^2 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa [one_div] using f.lower i)
      (sq_le_sq.mpr ((coord_le _ _).trans (le_abs_self _))) (sq_nonneg _) (by linarith [f.one])
  unfold radial
  linarith only [u 0,u 1,u 2,mul_nonneg (zero_le_one.trans f.one) (sq_nonneg ‖y‖)]

theorem radial_lower (y : Triple) : ‖y‖^2 ≤ 4*radial z y := by
  apply (Real.le_sqrt (norm_nonneg _) (by have := f.nonneg y; positivity)).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) (by have := f.nonneg y; positivity)).mpr
  rw [sq_abs]
  have u (i : Fin 3) : 0 ≤ y i ^ 2 / z i := div_nonneg (sq_nonneg _) (f.pos i).le
  have v : y i^2 ≤ y i^2 / z i :=
    le_div_self (sq_nonneg _) (f.pos i)
      ((le_abs_self _).trans ((coord_le _ _).trans f.zle))
  apply v.trans
  unfold radial
  fin_cases i <;> norm_num <;> linarith only [u 0,u 1,u 2]

theorem grad_upper (y : Triple) : ‖grad z y‖ ≤ p*‖y‖/2 := by
  have pp := zero_le_one.trans f.one
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_eq_abs,grad,abs_div,abs_of_pos (mul_pos (by norm_num) (f.pos i))]
  have := mul_le_mul (f.lower i) (coord_le y i) (abs_nonneg _) pp
  exact le_trans (le_of_eq (by rw [div_eq_mul_inv, mul_inv_rev]; ring :
    |y i| / (2*z i) = 1/2*(1/z i*|y i|)))
    ((mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring))

theorem wr (y : Triple) {w : ℝ} (hw : radial z y ≤ w) : ‖grad z y‖^2 ≤ p^2*w := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (f.grad_upper y) 2).trans
  linarith only [mul_le_mul_of_nonneg_left (f.radial_lower y) (sq_nonneg p),
    mul_le_mul_of_nonneg_left hw (sq_nonneg p)]

theorem wgrad {y : Triple} (hy : radial z y ≤ p^2*t) :
    ∀ i, 0 ≤ weight (grad z y) i ∧ weight (grad z y) i ≤ p^4*t := by
  intro i
  let w := grad z y
  have ht : |w (i+1)-w (i+2)| ≤ 2*‖w‖ := by
    linarith only [abs_sub (w (i+1)) (w (i+2)),coord_le w (i+1),coord_le w (i+2)]
  unfold weight
  refine ⟨by positivity,?_⟩
  change (w _-w _)^2/4 ≤ _
  have hw : ‖w‖^2 ≤ p^2*(p^2*t) := f.wr _ hy
  linarith only [hw,sq_le_sq.mpr (ht.trans (le_abs_self _))]

theorem mt : ∀ i, 0 ≤ metric z i ∧ metric z i ≤ p := by
  intro i
  have := f.pos (i+1)
  have := f.pos (i+2)
  unfold metric
  exact ⟨by positivity,by linarith [f.lower (i+1),f.lower (i+2),f.one]⟩

theorem total_step (x v : Position) : Steering.total (step z x v) = 0 := by
  rw [step,total_sub,total_coordinate f.pos f.total,total_coordinate f.pos f.total,sub_self]

end Regular
namespace Segment
variable (f : Segment p h ε z as)
include f

theorem steps (a : Tube p t (radial z y) h) (x : Position) :
    (Move.run as x).All (fun v => dot (grad z y) (step z x v) ^ 2 ≤ p^200*t ∧
      |radial z (step z x v)| ≤ p^120) := by
  have pp := a.p_pos
  have tp := a.t_pos
  have b : ‖grad z y‖^2 ≤ p^4*t := by linarith only [f.toRegular.wr _ a.radius]
  apply all_imp (path f.toRegular f.long f.time x)
  intro v hv
  have hs : ‖step z x v‖^2 ≤ p^64 := by
    apply pow_le_pow_left₀ (norm_nonneg _) (hv.trans _) 2 |>.trans
    · exact (show (p^32)^2 = p^64 by ring).le
    have hb : 4 ≤ p := by linarith only [f.big]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hb pp.le) a.large
      (by linarith [f.long]) (by positivity)).trans_eq (by ring)
  constructor
  · apply (sq_le_sq.mpr ((dot_le _ _).trans (le_abs_self _))).trans
    have hm : (3:ℝ) ≤ p := by linarith only [f.big]
    calc
      _ = 3^2 * ‖grad z y‖^2 * ‖step z x v‖^2 := by ring
      _ ≤ p^2 * (p^4*t) * p^64 := by gcongr
      _ = p^70*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.one (by decide)) tp.le
  rw [abs_of_nonneg (f.toRegular.nonneg _)]
  apply (f.toRegular.radial_upper _).trans
  calc
    _ ≤ p*p^64 := mul_le_mul_of_nonneg_left hs pp.le
    _ = p^65 := by ring
    _ ≤ _ := pow_le_pow_right₀ f.one (by decide)

theorem heat_step (a : Tube p t (radial z y) h) (ht : ε*t ≤ 1)
    (hy : total y = 0) (x : Position) :
    kernel p t (radial z y) ≤
      (Move.run as x).expect (fun v => kernel p (t-h) (radial z (y+step z x v))) := by
  simp_rw [radial_expand]
  have pp := a.p_pos
  have tp := a.t_pos
  have hp : 10^12 ≤ p := by linarith only [f.big]
  have te : 1 ≤ t := (one_le_pow₀ f.one).trans a.clock
  have pe := f.nonneg
  apply heat a (f.steps a x)
  · have w : ‖grad z y‖ ≤ p^2*t := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [f.toRegular.wr _ a.radius,
        mul_le_mul_of_nonneg_left (le_self_pow₀ te (by decide : (2:ℕ) ≠ 0))
          (show 0 ≤ p^4 by positivity)]
    apply (f.mean x _).trans
    calc
      _ ≤ p*(p^2*t)*p*ε := by gcongr;linarith only [hp]
      _ = p^4*(ε*t) := by ring
      _ ≤ p^4*1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by rw [mul_one];exact pow_le_pow_right₀ f.one (by decide)
  · have e := (abs_le.mp (f.trace f.toRegular.mt x)).2
    simp_rw [fun v => radial_eq z _ (f.toRegular.total_step x v)] at e
    have hq : 10^12*p ≤ p^14 :=
      (mul_le_mul_of_nonneg_right hp pp.le).trans
        ((pow_two _).symm.le.trans (pow_le_pow_right₀ f.one (by decide)))
    linarith only [e,hq,congrArg (fun b => h*b) (radial_trace f.toRegular)]
  have e := (abs_le.mp (f.trace (f.toRegular.wgrad a.radius) x)).1
  simp_rw [fun v => linear_sq (grad z y) _ (f.toRegular.total_step x v),linear_trace f.toRegular hy] at e
  have hq : 10^12*p^4 ≤ p^14 :=
    (mul_le_mul_of_nonneg_right hp (show 0 ≤ p^4 by positivity)).trans
      ((pow_succ' p 4).symm.le.trans (pow_le_pow_right₀ f.one (by decide)))
  linarith only [e,mul_le_mul_of_nonneg_right hq tp.le]

end Segment
end BorderRank.Exceptional.Planar
