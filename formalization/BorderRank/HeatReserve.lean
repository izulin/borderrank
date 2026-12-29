import BorderRank.HeatGameStep
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
theorem charge {b T r : ℝ} (hb : 0 < b) (h : b ≤ T) (hr : 0 ≤ r) :
    (b+r)*decay (b+r) ≤ (T+r)*decay T := by
  have p := hb.trans_le h
  rcases le_total T (b+r) with e|e
  · exact mul_le_mul (by linarith) (dec_mono p e) (dec_pos (by positivity)).le (by positivity)
  have l := rpow_le_rpow (by positivity : 0 ≤ b+r) e (by norm_num [Heat.a,δ] : 0 ≤ a)
  rw [Heat.a,sub_eq_add_neg,rpow_add (by positivity),rpow_one,rpow_add p,rpow_one] at l
  exact l.trans (mul_le_mul_of_nonneg_right (by linarith) (dec_pos p).le)

theorem wider_bound {T : ℝ} (ht : 0 < T) (r : ℝ) (hr : 0 ≤ r) :
    (1+r/T)*G T r ≤ 10*G T r+H T r/2 := by
  have u : 0 ≤ r/T := by positivity
  have e : H T r = exp (r/T/4)^2 * G T r := by
    unfold H G
    rw [sq,← exp_add,← mul_div_assoc,← exp_add]
    congr 2
    ring
  rw [e]
  have l : 1+r/T ≤ 10+exp (r/T/4)^2/2 := by
    nlinarith [add_one_le_exp (r/T/4),sq_nonneg (exp (r/T/4)-4)]
  linarith only [mul_le_mul_of_nonneg_right l (G_pos ht r).le]

theorem reserve : Reserve := by
  intro b T r hb h hr
  have p : 0 < b := by linarith
  have t := p.trans_le h
  have k := coeff_pos p
  have d := dec_pos t
  have g := G_pos t r
  have u : (b+r)*decay (b+r)*G T r/T ≤ decay T * (10*G T r+H T r/2) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (charge p h hr) g.le) t.le).trans ?_
    convert mul_le_mul_of_nonneg_left (wider_bound t r hr) d.le using 1
    field_simp
  have v : coeff b * decay T * (A+10) ≤ 1/10 := by
    have n := Apos
    linarith only [mul_le_mul_of_nonneg_right (coeff_high p h) (by positivity : 0 ≤ A+10),Amax]
  unfold E
  linarith only [mul_le_mul_of_nonneg_left u k.le,mul_le_mul_of_nonneg_right v g.le]

theorem weight_control {b T r : ℝ} (hb : 1 ≤ b) (h : b ≤ T) (hr : 0 ≤ r) :
    G T r + coeff b*(decay T*H T r) ≤ 2*(G T r + coeff b*E b T r) := by
  have t : 0 < T := by linarith
  linarith only [reserve hb h hr,G_pos t r]
end BorderRank.Tripod.Capped.Heat
