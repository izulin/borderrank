import BorderRank.ExceptionalCalendar

/-! # Velocity, Fisher densities and the local running cost -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Line
open Steering Real Finset Stop Gauss
variable {k i j : ℕ} {s t a : ℝ} {u : Mix ℕ}

def rad (m x : Pt) := (dx true m x^2+dx false m x^2)/2
theorem rad_nonneg (m x : Pt) : 0 ≤ rad m x := by unfold rad;positivity
theorem rad_ge (m x : Pt) (b : Bool) : dx b m x^2 ≤ 2*rad m x := by
  unfold rad
  cases b <;> linarith only [sq_nonneg (dx true m x),sq_nonneg (dx false m x)]

theorem Gaussian (ht : 0 < t) (m x : Pt) :
    norming^2*G t m x = exp (-rad m x/t)/t := by
  have n := norming_pos
  have p := sqrt_pos.mpr ht
  rw [G,bell,bell,base,base,div_mul_div_comm,← exp_add]
  have e : -(x.1-m.1)^2/(2*t) + -(x.2-m.2)^2/(2*t) = -rad m x/t := by
    simp only [rad,dx,X,ite_true,Bool.false_eq_true,ite_false];ring
  rw [e,mul_mul_mul_comm,← sq,← sq,sq_sqrt ht.le]
  field_simp

theorem Gaussian_le (ht : 1 ≤ t) (m x : Pt) : norming^2*G t m x ≤ 1 := by
  rw [Gaussian (zero_lt_one.trans_le ht)]
  exact (div_le_self (exp_pos _).le ht).trans (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rad_nonneg _ _)) (zero_le_one.trans ht)))

def tiny (k : ℕ) := exp (-(200*poly k))

theorem tiny_small (k : ℕ) : M k^6*tiny k ≤ dust k := by
  have h := mul_le_mul_of_nonneg_right (exp_scale k 6)
    (exp_pos (-(200*poly k))).le
  apply h.trans
  rw [← exp_add,dust,exp_le_exp,Nat.cast_ofNat]
  linarith only [poly_pos k]

theorem radial_tail (t : ℝ) (k : ℕ) :
    2*t*exp (-t) ≤ 1000*poly k*exp (-t)+tiny k := by
  rcases le_total t (500*poly k) with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-t)).le,
      show 0 < tiny k from exp_pos _]
  have h₁ : 0 ≤ poly k := (poly_pos _).le
  have h₂ : 2*t ≤ 4*exp (t/2) := by linarith only [add_one_le_exp (t/2)]
  have h₃ : exp (t/2)*exp (-t) ≤ tiny k/4 := by
    rw [← exp_add,le_div_iff₀ (by norm_num)]
    have e : (4:ℝ) ≤ exp (50*poly k) := by
      linarith only [add_one_le_exp (50*poly k),poly_ge k]
    apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
    rw [← exp_add,tiny,exp_le_exp]
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_right h₂ (exp_pos (-t)).le,
    h₃,mul_nonneg h₁ (exp_pos (-t)).le]

theorem drift_tail (k : ℕ) (ht : 1 ≤ t) (m x : Pt) (b : Bool) :
    norming^2*drift b t m x^2*G t m x ≤
      1000*poly k*(norming^2*G t m x/t)+tiny k := by
  have hp := zero_lt_one.trans_le ht
  have e : drift b t m x^2 ≤ 2*(rad m x/t)/t := by
    unfold drift
    rw [div_pow,neg_sq,show 2*(rad m x/t)/t = 2*rad m x/t^2 by ring]
    exact div_le_div_of_nonneg_right (rad_ge m x b) (sq_nonneg _)
  rw [mul_comm (norming^2),mul_assoc,Gaussian hp,neg_div]
  apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
  have h := div_le_div_of_nonneg_right (radial_tail (rad m x/t) k) (sq_nonneg t)
  have u := div_le_self (show 0 ≤ tiny k from (exp_pos _).le) (one_le_pow₀ (n:=2) ht)
  rw [add_div] at h
  simp only [div_eq_mul_inv,← inv_pow] at h u ⊢
  linarith only [h,u]

theorem Active.cost (f : Active k u) (hs : 0 ≤ s) (b : Bool) (x : Pt) :
    u.fish s b x ≤ 1000*poly k*u.rate s x + dust k := by
  have hp := poly_pos k
  apply (u.J_mixed hs b x).trans
  have h (j) (hj : j ∈ u.S) : u.B*drift b (s+u.τ j) (u.m j) x ^ 2*G (s+u.τ j) (u.m j) x ≤
      1000*poly k*(u.B/u.τ j*G (s+u.τ j) (u.m j) x)+tiny k := by
    have e := (smooth_one k).trans (f.time _ hj)
    rw [f.amp]
    apply (drift_tail k (e.trans (le_add_of_nonneg_left hs)) _ _ _).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (G_pos (u.posT hs hj) ..).le) (u.time _ hj) (le_add_of_nonneg_left hs)
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right f.size
    (show 0 ≤ tiny _ from (exp_pos _).le)).trans (tiny_small _))

theorem Active.rate_bound (f : Active k u) (hs : 0 ≤ s) (x : Pt) :
    u.rate s x * smooth k ≤ u.raw s x := by
  unfold Mix.rate Mix.raw
  rw [sum_mul]
  apply le_trans _ (le_add_of_nonneg_left u.pos.le)
  apply sum_le_sum
  intro j hj
  rw [mul_right_comm,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (G_pos (u.posT hs hj) ..).le
  rw [div_le_iff₀ (u.time j hj)]
  exact mul_le_mul_of_nonneg_left (f.time _ hj) u.large.le

theorem dust_floor (f : Large k) :
    dust k * smooth k ≤ floor k := by
  have h : smooth k ≤ M k := f.main_ge (by decide)
  apply (mul_le_mul_of_nonneg_left (h.trans (exp_main k)) (dust_pos k).le).trans
  rw [dust,← exp_add,floor,exp_le_exp]
  linarith only [poly_pos k]

theorem Active.speed (f : Active k u) (_g : Large k) (x : Pt) :
    ‖velocity u k x‖^2 ≤ 1000*poly k*ratio u k x + dust k/u.raw (smooth k) x := by
  have h (b) : u.speed (smooth k) b x ^ 2 ≤ 1000*poly k*ratio u k x +
      dust k/u.raw (smooth k) x := by
    have e := f.cost (smooth_pos k).le b x
    rw [u.J_eq (smooth_pos k).le] at e
    unfold ratio
    rw [← mul_div_assoc,← add_div,le_div_iff₀ (u.positive (smooth_pos k).le _),mul_comm]
    exact e
  rw [velocity,Prod.norm_def,norm_eq_abs,norm_eq_abs]
  rcases le_total |u.speed (smooth k) true x| |u.speed (smooth k) false x| with e|e
  · rw [max_eq_right e,sq_abs];exact h _
  rw [max_eq_left e,sq_abs]; exact h _

theorem Active.slow (f : Active k u) (g : Large k) (x : Pt) :
    ‖velocity u k x‖ ≤ 1/poly k := by
  have p := poly_pos k
  have h := u.positive (smooth_pos k).le x
  have e := f.rate_bound (smooth_pos k).le x
  have d := dust_floor g
  have b := u.floor (smooth_pos k).le x
  rw [f.base] at b
  apply le_of_sq_le_sq _ (by positivity)
  apply (f.speed g x).trans
  unfold ratio
  rw [← mul_div_assoc,← add_div,div_le_iff₀ h]
  apply le_of_mul_le_mul_right _ (smooth_pos k)
  have a : 1000*poly k+1 ≤ (1/poly k)^2*smooth k := by
    rw [smooth,div_pow,one_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [pmul g.big (by norm_num : (1001:ℝ) ≤ 10^40) (by decide : 3 < 6400),
      pmono k (by decide : 2 ≤ 3)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 1000*poly k by positivity),
    d,b,mul_le_mul_of_nonneg_right a h.le]

end BorderRank.Exceptional.Line
