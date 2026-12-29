import BorderRank.HeatGameStep
import BorderRank.TripodRadial

/-! At a maximizing list of deadlines the wider Gaussian excludes
deadlines far from the current radius. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def Hot (b T r : ℝ) := coeff b * E b T r < G T r

theorem radius_pos (y : Triple) : 0 ≤ radius y := by
  unfold radius dot
  rw [← sq,← sq,← sq]; positivity

theorem wide_ratio {T : ℝ} (_ht : 0 < T) (r : ℝ) :
    H T r = exp (r/T/2)*G T r := by
  unfold H G
  rw [← mul_div_assoc,← exp_add,show r/T/2+-r/T = -r/T/2 by ring]

theorem Hot.ratio {b T r : ℝ} (e : Hot b T r) (lo : Reserve)
    (hb : 1 ≤ b) (ht : b ≤ T) (hr : 0 ≤ r) :
    coeff b * decay T * exp (r/T/2) < 3 := by
  have hp : 0 < T := by linarith
  have h := (lo hb ht hr).trans_lt e
  rw [wide_ratio hp] at h
  apply (mul_lt_mul_iff_left₀ (G_pos hp r)).mp
  linarith only [h,G_pos hp r]

theorem Hot.window {b T r : ℝ} {s : Scale} (e : Hot b T r) (lo : Reserve)
    (hb : 1 ≤ b) (ht : b ≤ T) (hr : 0 ≤ r) (hs : b+r = s.p 6400) :
    Window s b T r := by
  refine ⟨hb,ht,hr,hs,?_⟩
  by_contra! lt
  have hp : 0 < T := by linarith
  have hu : s.p 100 ≤ 1+r/T := by
    rw [show 1+r/T = (T+r)/T by field_simp,le_div_iff₀ hp]
    have he : s.p 100*s.p 6300 = s.p 6400 := s.product _ _
    linarith only [ht,hs,he,mul_le_mul_of_nonneg_left lt.le (s.pp 100).le]
  have hd : s.p (-100) ≤ decay T := by
    rw [← s.d,← hs]
    apply dec_mono hp
    exact lt.le.trans ((s.mono (show (6300:ℤ) ≤ 6400 by decide)).trans_eq hs.symm)
  have hv : s.p 200/16 ≤ exp (r/T/2) := by
    have h₁ : s.p 100/4 ≤ exp (r/T/4) := by linarith [add_one_le_exp (r/T/4)]
    have h₂ := pow_le_pow_left₀ (div_nonneg (s.pp _).le (by norm_num)) h₁ 2
    rw [show r/T/2 = r/T/4+r/T/4 by ring,exp_add,← sq,
      ← show s.p 100 * s.p 100 = s.p 200 from s.product _ _]
    linarith only [h₂]
  have hc := mul_le_mul (coeff_low hb) hd (s.pp _).le (coeff_pos (by linarith)).le
  have hw := mul_le_mul hc hv (div_nonneg (s.pp _).le (by norm_num))
    (mul_pos (coeff_pos (by linarith)) (dec_pos hp)).le
  have hx : s.p (-100)*s.p 200 = s.p 100 := s.product _ _
  have hy : 10^40 ≤ s.p 100 := by
    exact s.large.trans ((s.first ▸ s.mono (show (1:ℤ) ≤ 100 by decide)) : s.q ≤ _)
  linarith only [hw,hx,hy,e.ratio lo hb ht hr]

theorem Hot.near {b T r : ℝ} (e : Hot b T r) (lo : Reserve)
    (hb : 1 ≤ b) (ht : b ≤ T) (hr : 0 ≤ r) (hT : T ≤ 2*b) :
    r ≤ 10^33*b := by
  have bp : 0 < b := by linarith
  have tp : 0 < T := by linarith
  have hd : decay b / 2 ≤ decay T := by
    apply le_trans _ (dec_mono tp hT)
    unfold decay
    rw [mul_rpow (by norm_num) bp.le,rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_self_of_one_le (by norm_num) (by norm_num [δ]))
  have hc : 1/(2*10^30) ≤ coeff b * decay T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (coeff_pos bp).le)
    unfold coeff
    have := dec_pos bp
    exact le_of_eq (by field_simp)
  have h₁ := (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_lt (e.ratio lo hb ht hr)
  have h₂ : r/T ≤ 10^32 := by linarith only [h₁,add_one_le_exp (r/T/2)]
  linarith only [(div_le_iff₀ tp).mp h₂,hT,bp]

theorem scale_exists {t : ℝ} (ht : 0 < t) (hh : 10^40 ≤ t^(1/6400:ℝ)) :
    ∃ s : Scale, t = s.p 6400 := by
  refine ⟨⟨_,hh⟩,?_⟩
  change t = (t^(1/6400:ℝ))^(6400:ℤ)
  rw [← rpow_intCast,← rpow_mul ht.le]
  norm_num

end BorderRank.Tripod.Capped.Heat
