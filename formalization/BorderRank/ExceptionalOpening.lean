import BorderRank.ExceptionalSource

/-! # Entropy budget at the starting point and the exponent on the line -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss
variable {k i j l : ℕ} {s t a : ℝ}

def power (a : ℝ) := min a (1/2)
def threshold (k : ℕ) (n : ℕ) (a : ℝ) := power a*log n-log (radius k)-7000*log (poly k)

theorem power_pos (h : Weight a) : 0 ≤ power a := le_min h.low (by norm_num)
theorem power_le (a : ℝ) : power a ≤ 1/2 := min_le_right ..

theorem combination (h : Weight a) {T X Y L V : ℝ} (ht : 0 ≤ T)
    (h₁ : X+Y ≤ 2*T*L) (h₂ : X-Y ≤ 2*T) (h₃ : Y ≤ V*T) :
    (a*X+(1-a)*Y)/2 ≤ T*(power a*L+(1-2*power a)*(V/2)+1) := by
  unfold power
  rcases le_total a (1/2) with g|g
  · rw [min_eq_left g]
    linarith only [mul_le_mul_of_nonneg_left h₁ h.low,
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1-2*a by linarith only [g]),ht]
  rw [min_eq_right g]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a-1/2 by linarith only [g]),
    mul_le_mul_of_nonneg_right h.high ht,ht]

theorem log_reduction (h : Weight a) {L A B C : ℝ} (hC : 0 ≤ C)
    (hl : L ≤ 20*C+2*B-A) :
    power a*L+(1-2*power a)*((3*C+2*B)/2)+1 ≤
      B-power a*A+20*C+1 := by
  linarith only [mul_le_mul_of_nonneg_left hl (power_pos h),
    mul_le_mul_of_nonneg_right (power_le a) hC,hC]

namespace Roster
variable (r : Roster k)

theorem kernel_start (hl : l ∈ r.S) :
    1/(16*(poly k^3*radius k^2)) ≤ r.kernel 0 l 0 := by
  have h₀ := r.away l hl
  have p := poly_pos k
  have q := radius_pos k
  have ht := (smooth_pos k).trans_le h₀
  have hb : rad (r.m l) 0 ≤ r.T l := by
    simp only [rad,dx,X,ite_true,Bool.false_eq_true,ite_false,Prod.fst_zero,Prod.snd_zero,
      r.axis _ hl,sub_zero,zero_sub,neg_sq]
    linarith only [r.near _ hl]
  have d : 1/4 ≤ exp (-rad (r.m l) 0/(smooth k+r.T l)) := by
    rw [← log_le_iff_le_exp (by norm_num),log_div (by norm_num) (by norm_num),log_one,
      show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),
      le_div_iff₀ (add_pos (smooth_pos k) ht)]
    linarith only [hb,mul_le_mul_of_nonneg_right Steering.Clock.logtwo.1
      (add_pos (smooth_pos k) ht).le,smooth_pos k]
  rw [kernel,r.home,Gaussian (add_pos (smooth_pos k) ht)]
  apply le_trans _ (div_le_div_of_nonneg_right d (add_pos (smooth_pos k) ht).le)
  rw [div_le_div_iff₀ (by positivity) (add_pos (smooth_pos k) ht)]
  linarith only [h₀,r.upper _ hl,ht]

theorem initial_mass : (r.ν:ℝ)/(16*(poly k^3*radius k^2)) ≤ r.total 0 0 := by
  rw [r.count,← mul_one_div,← nsmul_eq_mul,← sum_const,total_eq,r.initial]
  exact (sum_le_sum (fun _ hl => r.kernel_start hl)).trans
    (le_add_of_nonneg_left (floor_pos _).le)

theorem initial_gap :
    log (entropyCap k/r.total 0 0) ≤
      20*log (poly k)+2*log (radius k)-log r.ν := by
  have p := poly_pos k
  have q := radius_pos k
  have z := r.total_pos 0 0
  have pn : (0:ℝ) < r.ν := by exact_mod_cast r.nonempty
  have d := log_le_log (div_pos pn (by positivity)) r.initial_mass
  rw [log_div pn.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at d
  rw [log_div (entropyCap_pos k).ne' z.ne',entropyCap,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,Nat.cast_ofNat]
  have le : 4 ≤ log (poly k) := by
    have u := log_le_log (by norm_num : (0:ℝ) < 2^8) (show (2:ℝ)^8 ≤ poly k by
      linarith only [r.big])
    rw [log_pow,Nat.cast_ofNat] at u
    linarith only [u,Steering.Clock.logtwo.1]
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow,Nat.cast_ofNat] at d
  linarith only [d,le,Steering.Clock.logtwo.2]

theorem deposit_small : poly k^2*floor k ≤ r.total 0 0 := by
  have p := poly_pos k
  have q := radius_pos k
  apply le_trans _ r.initial_mass
  rw [le_div_iff₀ (by positivity)]
  have a : 16*poly k^2 ≤ M k :=
    (pmul r.big (by norm_num) (by decide : 2 < 8000)).trans r.top
  have b : M k^2*floor k ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (exp_scale k 2) (floor_pos _).le).trans
    rw [floor,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
    linarith only [p]
  have c : (1:ℝ) ≤ r.ν := by exact_mod_cast r.nonempty
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul a (all_time r.toLarge)
    (by positivity) (M_pos _).le) (floor_pos k).le,b,c]

def sideSum (b : Bool) := ∑ j ∈ Ico 0 (rounds k),
    span k*H (delay k 0 j) 0 ((r.board j).fish 0 b)

theorem initial_cost (a : ℝ) :
    r.reserve a 0 0 = poly k^2*floor k+(a*r.sideSum true+(1-a)*r.sideSum false)/2 +
      10^9/poly k * ∑ j ∈ Ico 0 (rounds k), span k*(r.board j).rate (delay k 0 j) 0 := by
  unfold reserve sideSum running
  simp_rw [source_eq k a _ _ (delay_pos (Nat.zero_le _) k)]
  rw [add_assoc]
  congr 1
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem weight_open (h : Weight a) :
    r.weight a 0 0 ≤ log (radius k)-power a*log r.ν+20*log (poly k)+10^9+2 := by
  have p := poly_pos k
  have t := r.total_pos 0 0

  have x := log_nonneg (poly_ge k)
  have b := combination h t.le (r.toll_total 0) r.trace (r.vertical 0 rfl)
  have q := log_reduction h x r.initial_gap
  have d := mul_le_mul_of_nonneg_left (r.plain_bill (Nat.zero_le _) 0)
    (show 0 ≤ 10^9/poly k by positivity)
  rw [show 10^9/poly k*(poly k*r.total 0 0) = 10^9*r.total 0 0 by field_simp] at d
  rw [weight,div_le_iff₀ t,r.initial_cost]
  unfold sideSum
  linarith only [d,b,r.deposit_small,mul_le_mul_of_nonneg_left q t.le]

theorem opening (h : Weight a) (large : 10^9 ≤ log (poly k)) :
    3 ≤ -r.weight a 0 0 - threshold k r.ν a := by
  unfold threshold
  linarith only [large,r.weight_open h]

theorem threshold_le (h : Weight a) :
    -7001*poly k ≤ threshold k r.ν a := by
  have p := log_le_sub_one_of_pos (poly_pos k)
  have e := (log_le_log (radius_pos k) ((le_self_pow₀ r.toLarge.radius_one
    (show (2:ℕ) ≠ 0 by decide)).trans ((le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (poly_ge k))).trans_eq (radius_identity k)))).trans (log_main _)
  unfold threshold
  linarith only [p,e,mul_nonneg (power_pos h) (log_nonneg
    (show (1:ℝ) ≤ r.ν by exact_mod_cast r.nonempty))]

end Roster
end BorderRank.Exceptional.Line
