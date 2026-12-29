import BorderRank.FlowDamp

/-! Off the emergency set the reserve is controlled at every remaining
deadline. In the final time interval the ordinary stop is affordable. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Scale
variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem cool (e : ¬g.emergencyAt u x i) :
    coeff g.b*decay (g.T x i)*exp (g.r x/g.T x i/2) ≤ (g.s x).p 12 := by
  let s := g.s x
  have p := a.tp a.mem
  by_cases h : g.T x i ≤ s.p 6400
  · have l : s.O 1 (log (g.T x i/g.d^2)) :=
      B.of_pos a.log_pos (by rw [s.first];linarith [a.small_log h,s.pos])
    have r : s.O 1 (g.r x/g.T x i) :=
      B.of_pos (div_nonneg (g.radius x) p.le)
        (by rw [s.first];linarith only [a.restrained e,a.small_log h,g.broad x,s.large])
    have w : s.O 1 g.W := B.of_pos g.wp.le (by rw [s.first];linarith only [g.broad x,g.wp])
    have x₁ : s.O 2 (10^8*g.W) := (B.scalar (s:=s) (10^8)).left w
    have x₂ : s.O 3 (1+log (g.T x i/g.d^2)+g.r x/g.T x i) :=
      ((B.scalar (s:=s) 1).sum l).sum r
    exact (a.price_upper e).trans ((le_abs_self _).trans ((x₁.left x₂).up (j:=12)).abs)
  have ht : g.r x/g.T x i/2 ≤ 8 := by
    have hs : g.b+g.r x = s.p 6400 := g.scale _
    have lt := (div_le_iff₀ p).mpr (by linarith [g.bg] : g.r x ≤ 1*g.T x i)
    linarith only [lt]
  have b := mul_le_mul (coeff_high (zero_lt_one.trans_le g.bg)
    (show g.b ≤ g.T x i by linarith [a.bp a.mem])) (short_exp ht) (exp_pos _).le (by norm_num)
  have z : 1 ≤ s.p 12 := by simpa using s.mono (show (0:ℤ) ≤ 12 by decide)
  linarith only [b,z]

theorem hot (e : ¬g.emergencyAt u x i) (j : ℕ) (h : j ∈ I) :
    coeff g.b*decay (g.T x j)*exp (g.r x/g.T x j/2) ≤ (g.s x).p 12 := by
  have p := a.tp a.mem
  have c := coeff_pos (zero_lt_one.trans_le g.bg)
  have y := div_le_div_of_nonneg_left (g.radius x) p (a.least j h)
  apply le_trans _ (a.cool e)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (dec_mono p (a.least j h)) c.le)
    (exp_le_exp.mpr (by linarith only [y])) (exp_pos _).le (mul_pos c (dec_pos p)).le

theorem stopping (e : ¬g.emergencyAt u x i) (h : 2*g.T x i ≤ 3*g.b) :
    g.b ≤ g.remain x i ∧ g.remain x i ≤ 2*g.b ∧
    ‖g.y x‖ ≤ g.C*g.d ∧ g.H i ≤ g.C*exp (g.t x-u) := by
  have bp : 0 < g.B₀ := zero_lt_one.trans_le g.bp
  have d := g.dp
  have p := a.tp a.mem
  have q : g.T x i ≤ 2*g.b := by linarith
  have v : log (g.T x i/g.d^2) ≤ log (2*g.B₀) := by
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    unfold Board.b at q
    linarith only [q]
  let A := g.W*(1+log (2*g.B₀))
  have z : g.W+log (2*g.B₀) ≤ A := by
    unfold A
    linarith only [le_mul_of_one_le_left (log_nonneg (by linarith [g.bp] : 1 ≤ 2*g.B₀))
      g.toConstants.one]
  have wa : g.W ≤ A := by linarith [log_nonneg (by linarith [g.bp] : 1 ≤ 2*g.B₀)]
  have ap : 0 < A := g.wp.trans_le wa
  have m : g.r x/g.T x i ≤ 10^5*A := by
    linarith only [a.restrained e,v,z,wa,ap]
  refine ⟨a.phase_end.1,a.phase_end.2.1.trans q,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans g.cl) d.le)
    have b : 10^50*A*g.B₀ ≤ g.C^2 := by
      apply le_trans _ (le_self_pow₀ g.cl (by decide : 2≠0))
      exact (by unfold A;ring : 10^50*A*g.B₀ = 10^50*g.W*(1+log (2*g.B₀))*g.B₀).trans_le g.cost
    have c := mul_le_mul_of_nonneg_left q ap.le
    unfold Board.b at c
    linarith only [g.norm_bound x,(div_le_iff₀ p).mp m,c,
      mul_le_mul_of_nonneg_right b (sq_nonneg g.d),show 0 ≤ A*g.B₀*g.d^2 by positivity]
  · have c : exp (10^50*A) ≤ g.C := by unfold A;rw [← mul_assoc];exact g.price
    apply le_trans _ (mul_le_mul_of_nonneg_right c (exp_pos _).le)
    rw [← exp_add,← log_le_log_iff (g.H_pos a.belongs) (exp_pos _),log_exp]
    linarith only [a.bill,a.small_tax,m,wa,g.toConstants.one]

end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
