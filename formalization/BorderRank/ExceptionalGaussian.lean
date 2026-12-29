import BorderRank.ExceptionalPlane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Gaussian averages for the line test

The normalizing integral is used symbolically. Its numerical value is
irrelevant. The derivative identity gives the first two centered moments. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Set Topology
variable {s t : ℝ}

def base (t x : ℝ) := exp (-(x^2)/(2*t))
def norming : ℝ := ∫ x, base 1 x
def bell (t m x : ℝ) := base t (x-m)/(√t*norming)

theorem base_pos (t x : ℝ) : 0 < base t x := exp_pos _
theorem base_one (ht : 0 < t) (x : ℝ) : base t x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) (by positivity))

theorem laplace : Integrable (fun x : ℝ => exp (-|x|)) := by
  have h : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) := by
    have u : IntegrableOn (fun x : ℝ => -exp (-x)) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonpos' (g:=fun x => exp (-x))
        (fun x _ => by simpa using ((hasDerivAt_id' x).neg.exp))
        (fun x _ => neg_nonpos.mpr (exp_pos _).le) tendsto_exp_neg_atTop_nhds_zero
    simpa using u.neg
  have p : IntegrableOn (fun x : ℝ => exp (-|x|)) (Ioi 0) :=
    h.congr_fun (fun x hx => by simp [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  rw [← integrableOn_univ,← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,p⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,abs_neg,neg_preimage,neg_Iio,neg_zero] using p

theorem base_int (ht : 0 < t) : Integrable (base t) := by
  apply (laplace.const_mul (exp (t/2))).mono'
  · unfold base;fun_prop
  apply ae_of_all
  intro x
  rw [norm_eq_abs,abs_of_pos (base_pos ..),base,← exp_add,exp_le_exp,
    div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (|x|-t),sq_abs x]

theorem norming_pos : 0 < norming := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=0) _
    (base_int zero_lt_one) (fun x => (base_pos ..).le) (base_pos ..).ne'
  unfold base;fun_prop

theorem base_integral (ht : 0 < t) : ∫ x, base t x = √t*norming := by
  have hp := sqrt_pos.mpr ht
  have he (x : ℝ) : base t x = base 1 ((√t)⁻¹*x) := by
    unfold base
    congr 1
    field_simp
    rw [sq_sqrt ht.le]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,inv_inv,abs_of_pos hp,smul_eq_mul]
  rfl

theorem bell_pos (ht : 0 < t) (m x : ℝ) : 0 < bell t m x :=
  div_pos (base_pos ..) (mul_pos (sqrt_pos.mpr ht) norming_pos)

theorem bell_int (ht : 0 < t) (m : ℝ) : Integrable (bell t m) :=
  ((base_int ht).comp_sub_right m).div_const _

theorem bell_integral (ht : 0 < t) (m : ℝ) : ∫ x, bell t m x = 1 := by
  unfold bell
  rw [integral_div,integral_sub_right_eq_self,base_integral ht,
    div_self (mul_pos (sqrt_pos.mpr ht) norming_pos).ne']

theorem base_bound (ht : 0 < t) (x : ℝ) :
    (1+x^2)*base t x ≤ (1+4*t)*base (2*t) x := by
  have pp := base_pos (2*t) x
  have he : base t x = base (2*t) x*base (2*t) x := by
    rw [base,base,← exp_add]
    congr 1
    ring
  have hb : x^2*base (2*t) x ≤ 4*t := by
    rw [base,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x^2/(2*(2*t))))
      (show 0 ≤ 2*(2*t) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)] at h
    linarith only [h,ht]
  rw [he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pp.le
  linarith only [hb,base_one (by positivity : 0 < 2*t) x]

theorem moment_int (ht : 0 < t) (m : ℝ) (d : ℕ) (hd : d ≤ 2) :
    Integrable (fun x => (x-m)^d*bell t m x) := by
  have p := sqrt_pos.mpr ht
  have e := norming_pos
  apply (((base_int (by positivity : 0 < 2*t)).comp_sub_right m).const_mul
    (1+4*t) |>.div_const (√t*norming)).mono'
  · unfold bell base;fun_prop
  apply ae_of_all
  intro x
  rw [norm_eq_abs,abs_mul,abs_of_pos (bell_pos ht ..),bell,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (base_bound ht _)
  apply mul_le_mul_of_nonneg_right _ (base_pos ..).le
  interval_cases d
  · simp [sq_nonneg]
  · rw [pow_one]
    linarith only [sq_nonneg (|x-m|-1/2),sq_abs (x-m)]
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

theorem bell_deriv (_ht : 0 < t) (m x : ℝ) :
    HasDerivAt (bell t m) (-(x-m)/t * bell t m x) x := by
  unfold bell base
  convert (((((hasDerivAt_id' x).sub_const m).pow 2).neg.div_const (2*t)).exp.div_const
    (√t*norming)) using 1
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

theorem bell_first (ht : 0 < t) (m : ℝ) :
    ∫ x, (x-m)*bell t m x = 0 := by
  have h := moment_int ht m 1 (by decide)
  simp only [pow_one] at h
  apply integral_eq_zero_of_hasDerivAt_of_integrable _ h ((bell_int ht m).const_mul (-t))
  intro x
  convert (bell_deriv ht m x).const_mul (-t) using 1
  field_simp

theorem bell_second (ht : 0 < t) (m : ℝ) :
    ∫ x, (x-m)^2*bell t m x = t := by
  have h := moment_int ht m 1 (by decide)
  simp only [pow_one] at h
  have g := moment_int ht m 2 (by decide)
  have b := (bell_int ht m).const_mul t
  have hd (x) : HasDerivAt (fun r => t*((r-m)*bell t m r))
      (t*bell t m x - (x-m)^2*bell t m x) x := by
    convert (((hasDerivAt_id' x).sub_const m).mul (bell_deriv ht m x)).const_mul t using 1
    field_simp
    ring
  have e := integral_eq_zero_of_hasDerivAt_of_integrable hd (b.sub g) (h.const_mul t)
  rw [integral_sub b g,integral_const_mul,bell_integral ht,mul_one] at e
  linarith

end BorderRank.Exceptional.Gauss
