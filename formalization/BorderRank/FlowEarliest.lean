import BorderRank.FlowMarginal

/-! Sparsity converts the mass at the earliest remaining deadline
into a bound on the cost of stopping there. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Board
variable (g : Board)
def H (i : ℕ) := g.f i * √(g.sumW/(g.M*logarithm (g.d^2) g.M))
theorem logs : 0 < logarithm (g.d^2) g.M :=
  log_pos (by have := g.mp; have := g.dp; linarith [show 0 < (g.M:ℝ)/g.d^2 by positivity])
theorem H_pos {i : ℕ} (hi : i ∈ g.S) : 0 < g.H i := by
  have := g.mp
  have := g.logs
  have := g.fees i hi
  have := g.ss
  unfold H
  positivity
end Board

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Live
variable (a : Live g K u x I)
def m := a.l.M (g.n x) (g.r x) 0
def tax := a.l.tax (g.n x) (g.r x) (g.a x)
include a
theorem costs : ∀ i ∈ a.l.I, 0 < a.l.fee i := fun _ hi => g.fee_pos (a.sub hi)
theorem mp : 0 < a.m := Calendar.mass_pos a.trace a.good.1 a.costs _
theorem upper : a.m ≤ 1 := by
  unfold m
  rw [Calendar.mass_sum]
  apply le_trans _ a.l.budget
  refine sum_le_sum fun i hi => mul_le_of_le_one_right (a.l.pos _ hi) ?_
  exact (gaussian_le (a.tp hi) (g.radius x)).trans
    (div_le_self zero_le_one (by linarith [a.bp hi,g.bg]))
theorem positive_log :
    a.tax < log ((g.M:ℝ)^2/g.sumW)/2 + 10^5*g.W + g.t x - u + log a.m/2 := by
  have p := a.positive
  change 0 < log ((g.M:ℝ)^2/g.sumW)/2 + 10^5*g.W + g.t x - u + (log a.m/2 - a.tax) at p
  linarith only [p]

end Live

structure Earliest (g : Board) (K : ℕ) (u : ℝ) (x : Position) (I : Finset ℕ) (i : ℕ)
    : Prop extends Live g K u x I where
  mem : i ∈ I
  last : ∀ j ∈ I, j ≤ i

namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem belongs : i ∈ g.S := a.sub a.mem
theorem first (j) (hj : j ∈ I) : g.due i ≤ g.due j := by
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.last j hj)) g.drift.le) _
theorem least (j) (hj : j ∈ I) : g.T x i ≤ g.T x j := sub_le_sub_right (a.first j hj) _
theorem small_tax : -1-10*(g.r x/g.T x i) ≤ a.tax :=
  Calendar.tax_low a.trace (g.radius x) a.mp (a.tp a.mem) a.least (g.skew_bound x)
theorem marginal :
    coeff g.b*decay (g.T x i)*exp (g.r x/g.T x i/2) ≤
      4+2*a.tax + 40*(g.r x/g.T x i) :=
  Calendar.marginal a.trace (g.radius x) (g.skew_bound x) a.costs a.mem a.first (a.wins i)

theorem distance_bound (j) (hj : j ∈ I) : g.d^2 + distance i j ≤ 2*g.L*g.T x j := by
  have d : g.d^2 ≤ g.b := le_mul_of_one_le_left (sq_nonneg _) g.bp
  have hi := a.last j hj
  have hd : distance i j = i-j := by unfold distance;omega
  rw [hd,Nat.cast_sub hi]
  have e := mul_le_mul_of_nonneg_right g.pace
    (sub_nonneg.mpr (Nat.cast_le.mpr hi : (j:ℝ) ≤ i))
  have h := mul_le_mul_of_nonneg_right g.lge (a.tp hj).le
  have t := mul_le_mul_of_nonneg_left (a.tp a.mem).le (zero_le_one.trans g.lge)
  have h' := a.bp hj
  unfold Board.T Board.due at t h h' ⊢
  linarith only [t,h,h',e,d]

theorem nearby : g.M*a.m ≤ 2*g.L*near g.S (g.d^2) (fun j => 1/g.f j^2) i := by
  have p := g.mp
  have d := g.dp
  have q := zero_lt_one.trans_le g.lge
  rw [Live.m,Calendar.mass_sum,near,mul_sum,mul_sum]
  apply le_trans (b:=∑ j ∈ I, 2*g.L*(1/g.f j^2*weight (g.d^2) i j))
  · apply sum_le_sum
    intro j hj
    change g.M*(1/g.f j^2/g.M*Heat.G (g.T x j) (g.r x)) ≤ _
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne',mul_left_comm (2*g.L)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (gaussian_le (a.tp hj) (g.radius x)).trans
    rw [weight,mul_one_div,div_le_div_iff₀ (a.tp hj) (by positivity),one_mul]
    exact a.distance_bound j hj
  exact sum_le_sum_of_subset_of_nonneg a.sub (fun _ _ _ => by unfold weight; positivity)

theorem bill : log (g.H i) ≤ g.t x-u + 10^6*g.W - a.tax := by
  have l := g.logs
  have p := g.mp
  have v := g.ss
  have w := a.mp
  have h := zero_lt_one.trans_le (g.fees i a.belongs)
  have b := a.nearby.trans (mul_le_mul_of_nonneg_left (g.sparse i a.belongs)
    (by linarith [g.lge]))
  have hp : 0 < (g.M:ℝ)^2/g.sumW := by positivity
  have h₁ : (g.M:ℝ)^2/g.sumW*a.m*(g.H i)^2 ≤ 16*g.L := by
    rw [Board.H,mul_pow,sq_sqrt (by positivity)]
    field_simp at b ⊢
    linarith only [b]
  have he := log_le_log (mul_pos (mul_pos hp w) (sq_pos_of_pos (g.H_pos a.belongs))) h₁
  rw [log_mul (mul_pos hp w).ne' (by have := g.H_pos a.belongs;positivity),
      log_mul hp.ne' w.ne',log_pow] at he
  norm_num at he
  linarith only [a.positive_log,he,log_le_sub_one_of_pos (by linarith [g.lge] : 0 < 16*g.L),
    g.span,g.one,g.lge]

end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
