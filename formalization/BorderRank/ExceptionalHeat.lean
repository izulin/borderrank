import BorderRank.ExceptionalTrial
import BorderRank.HeatWindow

/-! # The unbiased stopping kernel
A small positive power of the remaining time pays for the finite mesh
and covariance errors. On the relevant time horizon it costs a constant
factor. We reuse the expansion for single kernels of Appendix C. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod.Capped.Heat Real Steering
open Scale

def kernel (p t r : ℝ) := exp (-r/t)/t^(1+1/p)

variable {p t r h u v : ℝ} {α : Type*} {μ : Law α} {L C : α → ℝ}

theorem kernel_pos (p : ℝ) (ht : 0 < t) (r : ℝ) : 0 < kernel p t r := by
  unfold kernel;positivity

theorem kernel_le (hp : 0 < p) (ht : 1 ≤ t) (r : ℝ) :
    kernel p t r ≤ exp (-r/t)/t := by
  unfold kernel
  exact div_le_div_of_nonneg_left (exp_pos _).le (zero_lt_one.trans_le ht)
    (self_le_rpow_of_one_le ht (le_add_of_nonneg_right (by positivity)))

theorem kernel_one (hp : 0 < p) (ht : 1 ≤ t) (hr : 0 ≤ r) :
    kernel p t r ≤ 1/t := by
  apply (kernel_le hp ht _).trans
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hr) (zero_le_one.trans ht))) (zero_le_one.trans ht)

structure Tube (p t r h : ℝ) : Prop where
  big : 10^40 ≤ p
  clock : p^6390 ≤ t
  radius : r ≤ p^2*t
  nonneg : 0 ≤ r
  small : p^20 ≤ h
  large : h ≤ p^30

namespace Tube

variable (f : Tube p t r h)
include f

theorem p_pos : 0 < p := lt_of_lt_of_le (by norm_num) f.big
theorem t_pos : 0 < t := lt_of_lt_of_le (pow_pos f.p_pos _) f.clock

theorem t_gt : h < t :=
  f.large.trans_lt ((pow_lt_pow_right₀ (show 1 < p by linarith [f.big])
    (by decide : (30:ℕ)<6390)).trans_le f.clock)

theorem scale : ∃ s : Scale, p ≤ s.q ∧ t = s.p 6390 := by
  let q := t^((1:ℝ)/6390)
  have pt := f.t_pos
  have pp := f.p_pos
  have pu : p ≤ q := by
    have e := Real.rpow_le_rpow (pow_pos pp _).le f.clock
      (show (0:ℝ) ≤ 1/6390 by norm_num)
    rw [← Real.rpow_natCast_mul pp.le] at e
    norm_num at e
    exact e
  refine ⟨⟨q,f.big.trans pu⟩,pu,?_⟩
  change t = q ^ (6390:ℤ)
  unfold q
  rw [← rpow_intCast,← Real.rpow_mul pt.le]
  norm_num

theorem expansion (hL : u^2 ≤ p^200*t) (hC : |v| ≤ p^120) :
    kernel p t r * (1 - (u+v)/t + ((1+1/p)-r/t)*h/t + u^2/(2*t^2)-1/t) ≤
      kernel p (t-h) (r+(u+v)) := by
  obtain ⟨s,pl,et⟩ := f.scale
  have pt := f.t_pos
  have pp := f.p_pos
  have pw (n : ℕ) : p^n ≤ s.p n := by
    rw [Scale.p,zpow_natCast]
    exact pow_le_pow_left₀ pp.le pl _
  have ht : s.O (-6290) t⁻¹ := by
    rw [et,s.invP]
    exact (B.pwr s _).up
  have hr : s.O 6400 r := by
    apply B.of_pos f.nonneg (f.radius.trans _)
    rw [et]
    exact (mul_le_mul_of_nonneg_right (pw 2) (s.pp 6390).le).trans
      ((s.product _ _).le.trans (s.mono (by decide)))
  have ph := f.small
  have ph' := pow_pos pp 20
  have hkick : Kick s u v h := by
    refine ⟨B.of_abs ?_,(B.of_abs (hC.trans (pw 120))).up, B.of_pos (ph'.le.trans ph) (f.large.trans ?_)⟩
    · have sq : u^2 ≤ (s.p 3960)^2 := by
        apply hL.trans
        rw [et,pow_two,s.product]
        exact (mul_le_mul_of_nonneg_right (pw 200) (s.pp 6390).le).trans
          ((s.product _ _).le.trans (s.mono (by decide)))
      exact le_of_sq_le_sq (by simpa only [sq_abs] using sq) (s.pp _).le
    · exact (pw 30).trans (s.mono (by decide))
  have p₁ : 1 ≤ p := by linarith [f.big]
  have par : Param s t⁻¹ (1+1/p) 0 1 r t⁻¹ 0 :=
    ⟨B.self (inv_pos.mpr pt).le,by simp [Scale.B,(inv_pos.mpr pt).le],ht,
      B.scalar _ (by rw [abs_of_pos (by positivity)];linarith [(div_le_one pp).mpr p₁]),
      B.scalar 0,B.scalar 1,hr⟩
  have e := (par.expansion hkick).up (j:=0)
  rw [Scale.B,s.zero,one_mul,abs_le] at e
  let R := 1 + |u+v|
  have pa : 0 < R := by unfold R;positivity
  have pa' : 0 < R+(u+v) := by unfold R;linarith [neg_le_abs (u+v)]
  have eq := ratio_change (m:=1+1/p) (n:=0) (a:=1) (r:=r) (Y:=0)
    pt (sub_pos.mpr f.t_gt) pa pa' (.inr ⟨rfl,rfl⟩)
  simp only [profile,rpow_zero,one_mul,neg_one_mul] at eq
  unfold kernel
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold drr dr dt at e
  simp only [div_eq_mul_inv,← inv_pow,mul_inv_rev] at *
  linarith only [e.1]

end Tube

theorem heat (f : Tube p t r h)
    (path : μ.All (fun x => L x ^ 2 ≤ p^200*t ∧ |C x| ≤ p^120))
    (linear : μ.expect L ≤ p^14)
    (quad : μ.expect C ≤ h + p^14)
    (square : 2*r*h - p^14*t ≤ μ.expect (fun x => L x ^ 2)) :
    kernel p t r ≤ μ.expect (fun x => kernel p (t-h) (r+(L x+C x))) := by
  apply le_trans _ (Law.mono_on path (fun x hx => f.expansion hx.1 hx.2))
  rw [Law.expect_mul,Law.expect_sub,Law.expect_add,Law.expect_add,Law.expect_sub,
    Law.expect_div,Law.expect_add,Law.expect_const,Law.expect_const,Law.expect_div,Law.expect_const]
  apply le_mul_of_one_le_right (kernel_pos _ f.t_pos _).le
  have hp := f.p_pos
  have ht := f.t_pos
  have b : 4 ≤ p := by linarith [f.big]
  have a : 1 ≤ p := by linarith
  have hh : 4*p^15 ≤ h := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left b (pow_pos hp 15).le).trans
      ((pow_succ p 15).symm.le.trans ((pow_le_pow_right₀ a (by decide)).trans f.small))
  have he := one_le_pow₀ (n:=14) a
  field_simp
  linarith only [mul_le_mul_of_nonneg_right square hp.le,
    mul_le_mul_of_nonneg_left quad (mul_pos hp ht).le,
    mul_le_mul_of_nonneg_left linear (mul_pos hp ht).le,
    mul_le_mul_of_nonneg_left hh ht.le,
    mul_le_mul_of_nonneg_right he (mul_pos hp ht).le,
    mul_pos (pow_pos hp 15) ht]

end BorderRank.Exceptional.Planar
