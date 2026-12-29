import BorderRank.FlowEarliest

/-! Far from the central trajectories an emergency stop is already
affordable. Otherwise the earliest deadline controls the radial error. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Board
variable (g : Board)
def remain (x : Position) (i : ℕ) := g.due i-g.t x
def alarm (x : Position) (i : ℕ) :=
  g.U*(1+log (g.remain x i/g.d^2)+‖g.y x‖^2/g.remain x i)
def emergencyAt (u : ℝ) (x : Position) (i : ℕ) :=
  g.U*(1+‖g.y x‖) ≤ g.remain x i ∧ g.d^2 ≤ g.remain x i ∧
    exp (g.alarm x i)*g.f i*√(g.sumW/(g.M*logarithm (g.d^2) g.M)) ≤ exp (g.t x-u)
end Board

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem phase_end : g.b ≤ g.remain x i ∧ g.remain x i ≤ g.T x i ∧
    g.T x i ≤ 2*g.remain x i := by
  have l : (g.n x:ℝ) ≤ g.t x := Nat.floor_le a.good.2.1
  have h : g.t x < (g.n x:ℝ)+1 := Nat.lt_floor_add_one _
  have v := a.bp a.mem
  unfold Board.remain Board.T at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [g.bg,v,l,h]

theorem time_scale : g.d^2 ≤ g.remain x i :=
  (le_mul_of_one_le_left (sq_nonneg _) g.bp).trans a.phase_end.1
theorem scaled : g.d^2 ≤ g.T x i := a.time_scale.trans a.phase_end.2.1
theorem log_pos : 0 ≤ log (g.T x i/g.d^2) :=
  log_nonneg ((one_le_div (by have := g.dp;positivity)).mpr a.scaled)
theorem p : 0 < g.remain x i := (zero_lt_one.trans_le g.bg).trans_le a.phase_end.1
theorem norm_time : g.U*(1+‖g.y x‖) ≤ g.remain x i := by
  let s := g.s x
  have h : ‖g.y x‖ ≤ 2*s.p 3200 := by
    apply le_of_sq_le_sq _ (by have := s.pp 3200; positivity)
    rw [mul_pow,sq (s.p _),show s.p 3200*s.p 3200=s.p 6400 from s.product _ _]
    linarith only [g.norm_bound x,show g.b+g.r x=s.p 6400 from g.scale x,g.bg]
  have q : g.U ≤ s.p 1 := by
    rw [Scale.first]
    linarith only [g.emergency,g.toConstants.one,show 10^6*g.W ≤ s.q from g.broad x]
  have p : 1 ≤ s.p 3200 := by simpa using s.mono (show (0:ℤ) ≤ 3200 by decide)
  have z := mul_le_mul q (show 1+‖g.y x‖ ≤ 3*s.p 3200 by linarith)
    (by positivity) (s.pp _).le
  rw [mul_left_comm,show s.p 1*s.p 3200=s.p 3201 from s.product _ _] at z
  have e := (s.grow 3201).trans (s.mono (show (3201:ℤ)+1 ≤ 6397 by decide))
  linarith only [z,e,a.low a.mem,a.phase_end.2.2,s.pp 3201]

theorem stop (h : g.alarm x i + 10^6*g.W ≤ a.tax) : g.emergencyAt u x i := by
  refine ⟨a.norm_time,a.time_scale,?_⟩
  rw [mul_assoc]
  change exp (g.alarm x i)*g.H i ≤ _
  rw [← log_le_log_iff (mul_pos (exp_pos _) (g.H_pos a.belongs)) (exp_pos _),
    log_mul (exp_pos _).ne' (g.H_pos a.belongs).ne',log_exp,log_exp]
  linarith only [a.bill,h]

theorem threshold : g.alarm x i ≤ g.W*(1+log (g.T x i/g.d^2)+8*(g.r x/g.T x i)) := by
  have d := g.dp
  have p := a.p
  have r := g.radius x
  have q := a.tp a.mem
  have h := log_le_log (show 0 < g.remain x i/g.d^2 by positivity)
    (div_le_div_of_nonneg_right a.phase_end.2.1 (sq_nonneg _))
  have z : ‖g.y x‖^2/g.remain x i ≤ 8*(g.r x/g.T x i) := by
    rw [← mul_div_assoc,div_le_div_iff₀ p q]
    linarith only [mul_le_mul (g.norm_bound x) a.phase_end.2.2 q.le (by positivity)]
  have w := le_of_lt (show 0 < g.U by linarith [g.uge])
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h) z) w)
  exact mul_le_mul_of_nonneg_right g.emergency (by have := a.log_pos; positivity)

theorem price_upper (e : ¬g.emergencyAt u x i) :
    coeff g.b*decay (g.T x i)*exp (g.r x/g.T x i/2) ≤
      10^8*g.W*(1+log (g.T x i/g.d^2)+g.r x/g.T x i) := by
  have no := lt_of_not_ge (mt a.stop e)
  have h := div_nonneg (g.radius x) (a.tp a.mem).le
  linarith only [a.marginal,a.threshold,no,g.toConstants.one,a.log_pos,h,
    le_mul_of_one_le_left h g.toConstants.one,mul_nonneg g.wp.le a.log_pos]

end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
