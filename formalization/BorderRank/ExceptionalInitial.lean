import BorderRank.ExceptionalPlay

/-! # Initial value of the planar stopping strategy -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Stop
variable {k a j : ℕ} {c U R t s u b d : ℝ} {H : Arms} {w v : ℝ × ℝ}

theorem extra (ht : 0 < t) (hu : t ≤ M k) : t^(1+1/poly k) ≤ 2*t := by
  have p := poly_pos k
  have hf : (M k)^(1/poly k) ≤ 2 := by
    rw [M,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    have le : (k:ℝ)*(1/poly k) ≤ 1 := by
      rw [mul_one_div,div_le_one p]
      unfold poly;linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) le).trans_eq (rpow_one _)
  rw [rpow_add ht,rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow ht.le hu (by positivity)).trans hf) ht.le

theorem heat_initial (ht : 0 < t) (hu : t ≤ M k) (hd : d ≤ t) :
    1/(8*t) ≤ kernel (poly k) t d := by
  have e : 1/4 ≤ exp (-d/t) := by
    rw [← log_le_iff_le_exp (by norm_num),log_div (by norm_num) (by norm_num),log_one,
      show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),
      le_div_iff₀ ht]
    linarith only [hd,mul_le_mul_of_nonneg_right Clock.logtwo.1 ht.le]
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [extra ht hu,mul_le_mul_of_nonneg_right e ht.le]

theorem exp_small (f : Large k) : exp (-(poly k^2)) ≤ 1/(16*M k) := by
  have hm := M_pos k
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) hm.ne',M,log_pow]
  have e : (k:ℝ) ≤ poly k := by unfold poly;linarith
  linarith only [e,poly_pos k,f.big,mul_le_mul_of_nonneg_left f.big (poly_pos k).le,
    mul_le_mul_of_nonneg_left Clock.logtwo.2 (Nat.cast_nonneg (α:=ℝ) k),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem start_moment (f : Window k a R c U H w t) (hj : block k a j)
    (hv : dist v w ≤ width k) :
    1/(16*(poly k^3*radius k^2)) ≤ moment k H (target (start k a w) t) (logs v j) 0 first := by
  have ht := f.time_initial hj hv
  have u := (f.needs hj hv).2
  have hp := poly_pos k
  have hr := radius_pos k
  have h := heat_initial ((pow_pos hp _).trans_le ht) (u.trans (all_time f.room.toLarge))
    (f.lag_initial hj hv)
  rw [moment,sub_zero,clip,ite_eq_left ht]
  apply le_trans _ (le_max_right ..)
  have ha := (exp_small f.room.toLarge).trans (one_div_le_one_div_of_le
    (show 0 < 16*(poly k^3*radius k^2) by positivity)
    (mul_le_mul_of_nonneg_left (all_time f.room.toLarge) (by norm_num)))
  have hb := (one_div_le_one_div_of_le (mul_pos (by norm_num) ((pow_pos hp _).trans_le ht))
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 8))).trans h
  rw [show 1/(8*(poly k^3*radius k^2)) = 2*(1/(16*(poly k^3*radius k^2))) by
    field_simp;ring] at hb
  linarith only [ha,hb]

theorem budget (f : Large k) :
    (rounds k:ℝ)*(3072*poly k*eps k) ≤ 1/(32*(poly k^11*radius k^2)) := by
  have hp := poly_pos k
  have hm := M_pos k
  have he := eps_pos k
  have hr := radius_pos k
  rw [le_div_iff₀ (by positivity)]
  have h₁ : 32*poly k^11 ≤ M k :=
    (pmul f.big (by norm_num) (by decide : 11 < (8000:ℕ))).trans f.top
  have h₂ : 3072*poly k ≤ M k := by
    have h := pmul f.big (by norm_num : (3072:ℝ) ≤ 10^40) (by decide : 1 < (8000:ℕ))
    rw [pow_one] at h
    exact h.trans f.top
  have h₃ : radius k^2 ≤ M k := (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (poly_ge k))).trans_eq (radius_identity k)
  rw [← mul_assoc (32:ℝ)]
  calc
    _ ≤ M k * (M k * eps k) * (M k * M k) := by gcongr;exact f.rounds_le
    _ = eps k*M k^4 := by ring
    _ ≤ 1 := f.eps_le (by decide)

theorem initial_aux {n p r x e : ℝ} (hp : 10^40 ≤ p) (hr : 0 < r) (hn : 1 ≤ n)
    (he : e ≤ 1/(32*(p^11*r^2))) (hx : n*(1/(16*(p^3*r^2))) ≤ x) :
    level n 1 r / (r*p^7000) ≤ x/p^8 - 0 - e := by
  have pp : 0 < p := by linarith
  have pn := zero_lt_one.trans_le hn
  have low : e ≤ n/(32*(p^11*r^2)) :=
    he.trans (div_le_div_of_nonneg_right hn (by positivity))
  have high : n/(32*(p^11*r^2)) + n/(32*(p^11*r^2)) ≤ x/p^8 := by
    apply le_trans _ (div_le_div_of_nonneg_right hx (pow_pos pp 8).le)
    apply le_of_eq
    field_simp
    ring
  rw [Stop.level,div_one,rpow_one,div_div]
  have out : n/(r*(r*p^7000)) ≤ n/(32*(p^11*r^2)) := by
    apply div_le_div_of_nonneg_left pn.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right
      (pmul hp (by norm_num : (32:ℝ) ≤ 10^40) (by decide : 11 < 7000)) (sq_nonneg r)]
  linarith only [low,high,out]

end BorderRank.Exceptional.Planar
