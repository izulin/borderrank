import BorderRank.ExceptionalLedger

/-! # Positive running costs and their total mass -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss
variable {k i j : ℕ} {s t a : ℝ}

structure Weight (a : ℝ) : Prop where
  low : 0 ≤ a
  high : a ≤ 1

def source (k : ℕ) (a : ℝ) (u : Mix ℕ) (x : Pt) :=
  (a*u.fish 0 true x + (1-a)*u.fish 0 false x)/2 + 10^9/poly k*u.rate 0 x

theorem source_nice (k : ℕ) (a : ℝ) (u : Mix ℕ) : Nice (source k a u) := by
  have h := ((Nice.const a).times (u.niceJ le_rfl true)).plus
    ((Nice.const (1-a)).times (u.niceJ le_rfl false))
  unfold source
  simp only [div_eq_mul_inv]
  exact (h.times (Nice.const _)).plus ((Nice.const _).times (u.nice_rate le_rfl))

theorem source_nonneg (h : Weight a) (k : ℕ) (u : Mix ℕ) (x : Pt) :
    0 ≤ source k a u x :=
  add_nonneg (div_nonneg (add_nonneg (mul_nonneg h.low (u.J_nonneg le_rfl _ _))
    (mul_nonneg (sub_nonneg.mpr h.high) (u.J_nonneg le_rfl _ _))) (by norm_num))
    (mul_nonneg (div_nonneg (by norm_num) (poly_pos _).le) (u.rate_nonneg le_rfl _))

theorem source_eq (k : ℕ) (a : ℝ) (u : Mix ℕ) (x : Pt) (ht : 0 < t) :
    H t x (source k a u) =
      (a*H t x (u.fish 0 true)+(1-a)*H t x (u.fish 0 false))/2 +
        10^9/poly k*u.rate t x := by
  have e : source k a u = fun x =>
      (1/2)*(a*u.fish 0 true x + (1-a)*u.fish 0 false x) + 10^9/poly k*u.rate 0 x := by
    ext;unfold source;ring
  have h₁ := (Nice.const a).times (u.niceJ le_rfl true)
  have h₂ := (Nice.const (1-a)).times (u.niceJ le_rfl false)
  rw [e,H_add ht x ((Nice.const _).times (h₁.plus h₂))
    ((Nice.const _).times (u.nice_rate le_rfl)),
    H_smul,H_add ht x h₁ h₂,H_smul,H_smul,H_smul,u.smooth_rate ht le_rfl,add_zero]
  ring

theorem source_low (h : Weight a) (k : ℕ) (u : Mix ℕ) (x : Pt) :
    u.raw (smooth k) x/2 * energy a (velocity u k x) +
      10^9/poly k * u.rate (smooth k) x ≤ H (smooth k) x (source k a u) := by
  rw [source_eq k a u x (smooth_pos k)]
  have e (b : Bool) := u.J_smooth (smooth_pos k) le_rfl b x
  simp only [add_zero,u.J_eq (smooth_pos k).le] at e
  unfold velocity energy
  simp only
  linarith only [mul_le_mul_of_nonneg_left (e true) h.low,
    mul_le_mul_of_nonneg_left (e false) (sub_nonneg.mpr h.high)]

theorem source_high (h : Weight a) (g : Large k) {u : Mix ℕ} (f : Active k u) (x : Pt) :
    source k a u x ≤ 1000*poly k*u.rate 0 x+dust k := by
  have w := mul_le_mul_of_nonneg_left (f.cost le_rfl true x) h.low
  have z := mul_le_mul_of_nonneg_left (f.cost le_rfl false x) (sub_nonneg.mpr h.high)
  have lo := poly_pos k
  have t : 10^9/poly k ≤ 1 := (div_le_one lo).mpr (by linarith only [g.big])
  have hr := u.rate_nonneg le_rfl x
  unfold source
  linarith only [w,z,mul_le_mul_of_nonneg_right t hr,dust_pos k,
    mul_le_mul_of_nonneg_right (poly_ge k) hr,hr]

theorem source_bound (h : Weight a) (g : Large k) {u : Mix ℕ} (f : Active k u)
    (x : Pt) (ht : 0 < t) :
    H t x (source k a u) ≤ 1000*poly k*u.rate t x+dust k := by
  have w := (Nice.const (1000*poly k)).times (u.nice_rate le_rfl)
  apply (H_mono ht x (source_nice _ _ _) (w.plus (Nice.const _)) (source_high h g f)).trans
  rw [H_add ht x w (Nice.const _),H_smul,u.smooth_rate ht le_rfl,add_zero,H_const ht]

namespace Roster
variable (r : Roster k)

def running (a : ℝ) (i j : ℕ) (x : Pt) :=
  span k*H (delay k i j) x (source k a (r.board j))

def reserve (a : ℝ) (i : ℕ) (x : Pt) :=
  poly k^2*floor k+∑ j ∈ Ico i (rounds k), r.running a i j x

def weight (a : ℝ) (i : ℕ) (x : Pt) := r.reserve a i x/r.total i x

theorem running_pos (h : Weight a) (hi : i ≤ j) (x : Pt) :
    0 ≤ r.running a i j x :=
  mul_nonneg (span_pos _).le (H_nonneg (delay_pos hi _) _ (source_nonneg h _ _))

theorem deposit (h : Weight a) (i : ℕ) (x : Pt) :
    poly k^2*floor k ≤ r.reserve a i x :=
  le_add_of_nonneg_right (sum_nonneg (fun _ hj => r.running_pos h (mem_Ico.mp hj).1 _))

theorem weight_pos (h : Weight a) (i : ℕ) (x : Pt) : 0 ≤ r.weight a i x :=
  div_nonneg ((mul_nonneg (sq_nonneg _) (floor_pos _).le).trans (r.deposit h _ _))
    (r.total_pos i x).le

theorem exhausted (a : ℝ) (x : Pt) : r.weight a (rounds k) x = poly k^2 := by
  rw [weight,reserve,total_eq,r.expired,sum_empty,add_zero,Ico_self,sum_empty,add_zero,
    mul_div_cancel_right₀ _ (floor_pos _).ne']

theorem running_high (h : Weight a) (hij : i ≤ j) (x : Pt) :
    r.running a i j x ≤ 1000*poly k*(span k*(r.board j).rate (delay k i j) x)+span k*dust k := by
  unfold running
  exact (mul_le_mul_of_nonneg_left
    (source_bound h r.toLarge (r.active _) x (delay_pos hij _)) (span_pos _).le).trans_eq
    (by ring)

include r in
theorem small_sum (i : ℕ) : ∑ _j ∈ Ico i (rounds k), span k*dust k ≤ M k*dust k := by
  rw [sum_const,nsmul_eq_mul,← mul_assoc,Nat.card_Ico]
  have b : ((rounds k-i:ℕ):ℝ) ≤ rounds k := by exact_mod_cast Nat.sub_le ..
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right b (span_pos _).le).trans
      (r.toLarge.rounds_small.trans (by linarith only [M_pos k]))) (dust_pos _).le

theorem reserve_hi (h : Weight a) (hi : i ≤ rounds k) (x : Pt) :
    r.reserve a i x ≤ poly k^3*r.total i x := by
  have e := sum_le_sum (s:=Ico i (rounds k))
    (fun j hj => r.running_high h (mem_Ico.mp hj).1 x)
  rw [sum_add_distrib,← mul_sum] at e
  have d : M k*dust k ≤ floor k := by
    apply (mul_le_mul_of_nonneg_right (exp_main k) (dust_pos _).le).trans
    rw [dust,← exp_add,floor,exp_le_exp]
    linarith only [poly_pos k]
  have p := poly_pos k
  unfold reserve
  linarith only [e,r.small_sum i,d,r.total_floor i x,
    mul_le_mul_of_nonneg_left (r.plain_bill hi x) (show 0 ≤ 1000*poly k by positivity),
    mul_le_mul_of_nonneg_left (r.total_floor i x) (sq_nonneg (poly k)),
    mul_le_mul_of_nonneg_right (pmul r.big (by norm_num : (1002:ℝ) ≤ 10^40)
      (by decide : 2 < 3)) (r.total_pos i x).le,
    le_mul_of_one_le_left (r.total_pos i x).le (one_le_pow₀ (n:=2) (poly_ge k))]

theorem weighted_hi (h : Weight a) (hi : i ≤ rounds k) (x : Pt) :
    ∑ j ∈ Ico i (rounds k), r.running a i j x/delay k i j ≤
      poly k^3*r.fee i x+M k*dust k := by
  have e (j) (hj : j ∈ Ico i (rounds k)) : r.running a i j x/delay k i j ≤
      1000*poly k*(span k*(r.board j).rate (delay k i j) x/delay k i j)+span k*dust k := by
    have hi := (mem_Ico.mp hj).1
    apply (div_le_div_of_nonneg_right (r.running_high h hi x) (delay_pos hi k).le).trans
    rw [add_div,mul_div_assoc]
    exact add_le_add le_rfl (div_le_self (mul_nonneg (span_pos _).le (dust_pos _).le)
      ((smooth_one k).trans (delay_le hi k)))
  apply (sum_le_sum e).trans
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ (r.small_sum i)
  have p := poly_pos k
  linarith only [mul_le_mul_of_nonneg_left (r.weighted_bill hi x)
    (show 0 ≤ 1000*poly k by positivity),mul_le_mul_of_nonneg_right
    (pmul r.big (by norm_num : (3000:ℝ) ≤ 10^40) (by decide : 2 < 3)) (r.fee_nonneg i x)]

end Roster
end BorderRank.Exceptional.Line
