import BorderRank.FlowAlarm

/-! Taking logarithms in the emergency alternative bounds the radius
by the logarithm of the *relative* time. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

theorem decay_lower {T b d : ℝ} (p : 0 < d) (h : d^2 ≤ b) (l : b ≤ T) :
    1/(10^30*(T/d^2)) ≤ coeff b*decay T := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h
  have tp := bp.trans_le l
  have z := one_le_div bp |>.mpr l
  have r := rpow_le_self_of_one_le z (by norm_num [δ] : δ ≤ 1)
  have f : decay b / decay T ≤ T/d^2 := by
    unfold decay
    rw [rpow_neg bp.le,rpow_neg tp.le,inv_div_inv,← div_rpow tp.le bp.le]
    exact r.trans (div_le_div_of_nonneg_left tp.le (by positivity) h)
  have y := (div_le_iff₀ (dec_pos tp)).mp f
  rw [coeff,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity)
    (mul_pos (by norm_num) (dec_pos bp))]
  linarith only [y]

theorem tame {x W y : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ W) (hy : 1 ≤ y)
    (h : 1/(10^30*y)*exp (x/2) ≤ 10^8*W*(1+log y+x)) :
    x ≤ 10^4*W+8*log y := by
  have pw : 0 < W := zero_lt_one.trans_le hw
  have py : 0 < y := zero_lt_one.trans_le hy
  have e : 1+log y+x ≤ 4*y*exp (x/4) := by
    have a := add_one_le_exp (x/4)
    linarith only [log_le_sub_one_of_pos py,mul_le_mul_of_nonneg_left a py.le,
      le_mul_of_one_le_left hx hy,hy]
  have c := h.trans (mul_le_mul_of_nonneg_left e (by positivity))
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at c
  have z : exp (x/2) ≤ 10^40 * W * y^2 * exp (x/4) := by
    linarith only [c,show 0 ≤ W*y^2*exp (x/4) by positivity]
  have m := log_le_log (exp_pos _) z
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow] at m
  norm_num at m
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),log_le_sub_one_of_pos pw,m,hw]

theorem scale_budget (s : Scale) : 10^6*log s.q ≤ s.q := by
  have a := log_le_sub_one_of_pos (div_pos s.pos (by norm_num : (0:ℝ)<10^8))
  rw [log_div s.pos.ne' (by positivity),log_pow] at a
  norm_num at a
  linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),s.large]

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem restrained (e : ¬g.emergencyAt u x i) :
    g.r x/g.T x i ≤ 10^4*g.W+8*log (g.T x i/g.d^2) := by
  apply tame (div_nonneg (g.radius x) (a.tp a.mem).le) g.toConstants.one
    ((one_le_div (by have := g.dp;positivity)).mpr a.scaled)
  exact (mul_le_mul_of_nonneg_right
    (decay_lower (b:=g.b) g.dp (le_mul_of_one_le_left (sq_nonneg _) g.bp)
      (by linarith [a.bp a.mem])) (exp_pos _).le).trans (a.price_upper e)

theorem logT : log (g.T x i/g.d^2) ≤ log (g.T x i) :=
  log_le_log (div_pos (a.tp a.mem) (by have := g.dp;positivity))
    (div_le_self (a.tp a.mem).le (one_le_pow₀ g.unit))

theorem small_log (h : g.T x i ≤ (g.s x).p 6400) :
    100*log (g.T x i/g.d^2) ≤ (g.s x).q := by
  have z := a.logT.trans (log_le_log (a.tp a.mem) h)
  rw [Scale.p,log_zpow] at z
  norm_num at z
  linarith only [z,scale_budget (g.s x),log_nonneg (g.s x).one]

theorem win (e : ¬g.emergencyAt u x i) : (g.s x).p 6399 ≤ g.T x i := by
  by_cases h : g.T x i ≤ (g.s x).p 6400
  · let s := g.s x
    have lim : g.r x/g.T x i ≤ s.q-1 := by
      linarith only [a.restrained e,a.small_log h,g.broad x,s.large]
    apply le_of_mul_le_mul_left _ s.pos
    rw [show s.q*s.p 6399 = s.p 6400 by rw [← s.first,s.product]; rfl]
    linarith only [(div_le_iff₀ (a.tp a.mem)).mp lim,a.bp a.mem,g.scale x]
  exact ((g.s x).mono (show (6399:ℤ) ≤ 6400 by decide)).trans (not_le.mp h).le

end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
