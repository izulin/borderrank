import BorderRank.ExceptionalSpeed

/-! Price losses at the smoothing scale. -/
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {k : ℕ} {u : Mix ℕ}

theorem Active.speed_square (f : Active k u) (g : Large k) (x : Pt) :
    poly k * span k * ‖velocity u k x‖^2 ≤ 1 := by
  have p := poly_pos k
  have h := u.positive (smooth_pos k).le x
  have e := f.rate_bound (smooth_pos k).le x
  have b := u.floor (smooth_pos k).le x
  rw [f.base] at b
  have h₁ : ‖velocity u k x‖^2 * smooth k ≤ 1000*poly k+1 := by
    apply (mul_le_mul_of_nonneg_right (f.speed g x) (smooth_pos _).le).trans
    rw [ratio,← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_le_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left e p.le,dust_floor g,b]
  have h₂ : poly k * span k * (1000*poly k+1) ≤ smooth k := by
    unfold smooth
    linarith only [mul_le_mul_of_nonneg_left g.span_high (sq_nonneg (poly k)),
      mul_le_mul_of_nonneg_left g.span_high p.le,pmono k (show 31 ≤ 32 by decide),
      pmul g.big (show (1001:ℝ) ≤ 10^40 by norm_num) (show 32 < 6400 by decide)]
  apply le_of_mul_le_mul_right _ (smooth_pos k)
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos p (span_pos k)).le,h₂]

theorem early_tail (g : Large k) : 200*poly k*eps k ≤ exp (-(5*poly k)) := by
  have hp := poly_pos k
  have exp_le : exp (5*poly k) ≤ M k^20 := by
    rw [← le_log_iff_exp_le (pow_pos (M_pos k) 20),log_pow,M,log_pow]
    have h₀ : 10^40 ≤ (k:ℝ)+1 := g.big
    unfold poly
    push_cast
    linarith only [h₀,mul_le_mul_of_nonneg_left Clock.logtwo.1 (Nat.cast_nonneg (α:=ℝ) k)]
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left exp_le (by have := eps_pos k; positivity)).trans
  have pm : 200*poly k ≤ M k := (pmul g.big (show (200:ℝ) ≤ 10^40 by norm_num)
      (show 1 < 8000 by decide) |>.trans g.top) |>.trans' (by rw [pow_one])
  linarith only [mul_le_mul_of_nonneg_right pm (mul_nonneg (eps_pos k).le
    (pow_pos (M_pos k) 20).le),g.eps_le (show 21 ≤ 49 by decide)]

theorem Active.late_tail (f : Active k u) (g : Large k) (x : Pt) :
    12000*span k/poly k^2 * (dust k/u.raw (smooth k) x) ≤ exp (-(5*poly k)) := by
  have hp := poly_pos k
  have h₁ : 12000*span k/poly k^2 ≤ M k :=
    (div_le_self (mul_nonneg (by norm_num) (span_pos k).le) (one_le_pow₀ (poly_ge k))).trans
    ((mul_le_mul_of_nonneg_left g.span_high (by norm_num : (0:ℝ) ≤ 12000)).trans
      ((pmul g.big (show (12000:ℝ) ≤ 10^40 by norm_num) (show 30 < 8000 by decide)).trans g.top))
  have h₂ := (f.base.symm.le.trans (u.floor (smooth_pos k).le x))
  apply (mul_le_mul (h₁.trans (exp_main k))
    (div_le_div_of_nonneg_left (dust_pos k).le (floor_pos k) h₂)
    (div_nonneg (dust_pos k).le ((floor_pos k).le.trans h₂)) (exp_pos _).le).trans
  rw [dust,floor,← exp_sub,← exp_add,exp_le_exp]
  linarith

theorem Active.price_errors (f : Active k u) (g : Large k) (x : Pt) :
    6000*span k/poly k^2 * ‖velocity u k x‖^2 + 100*poly k*eps k ≤
      10^8*span k/poly k * ratio u k x + exp (-(5*poly k)) := by
  have hp := poly_pos k
  have hs := span_pos k
  have hr : 0 ≤ ratio u k x :=
    div_nonneg (u.rate_nonneg (smooth_pos k).le x) (u.positive (smooth_pos k).le x).le
  have hu := mul_le_mul_of_nonneg_left (f.speed g x)
    (show 0 ≤ 6000*span k/poly k^2 by positivity)
  rw [mul_add,show 6000*span k/poly k^2*(1000*poly k*ratio u k x) =
    6000000*span k/poly k * ratio u k x by field_simp;ring] at hu
  have h₁ : 6000000*span k/poly k * ratio u k x ≤ 10^8*span k/poly k * ratio u k x := by
    apply mul_le_mul_of_nonneg_right _ hr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hs.le) hp.le
  have h₂ : 12000*span k/poly k^2 = 2*(6000*span k/poly k^2) := by ring
  have h₃ := f.late_tail g x
  rw [h₂] at h₃
  linarith only [hu,h₁,h₃,early_tail g]

end BorderRank.Exceptional.Line
