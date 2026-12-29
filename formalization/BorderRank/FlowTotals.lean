import BorderRank.FlowCoeffs
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

namespace Calendar
variable (l : Calendar) (n : ℕ) (r : ℝ)
def gj := Jet.sum l.I fun i => (gJet (l.T n i) r).mul (l.fee i)
def ej := Jet.sum l.I fun i => ((eJet l.b (l.T n i) r).mul (coeff l.b)).mul (l.fee i)
def weight := ∑ i ∈ l.I, l.fee i*W l.b (l.T n i) r
theorem gj0 : (l.gj n r).val = l.M n r 0 := by simp [gj,Jet.sum,Jet.mul,M]
theorem gj1 : (l.gj n r).lin = -l.M n r 1 := by
  simp [gj,Jet.sum,Jet.mul,M,sum_neg_distrib,div_eq_mul_inv,mul_assoc]
theorem gjgen : (l.gj n r).gen r = 0 := by simp [gj,Jet.gen_sum,Jet.gen_mul]
theorem ej0 : (l.ej n r).val = l.e n r := by simp [ej,Jet.sum,Jet.mul,e]
end Calendar
namespace Region
variable (w : Region s l r n)
include w

theorem ejgen : (l.ej n r).gen r ≤ -(s.p (-102)*l.M n r 1) := by
  rw [Calendar.ej,Jet.gen_sum,Calendar.M,mul_sum,← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have f := w.win hi
  rw [Jet.gen_mul,Jet.gen_mul,egen f.tp f.rp,pow_one, mul_assoc _ (Heat.G _ _),← div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_left (negative f.bp f.tp f.pos) (coeff_pos f.bp).le
  have e := mul_le_mul_of_nonneg_left (g_le f.bp f.tp r) (s.pp (-102)).le
  have a := mul_le_mul_of_nonneg_left
    (show coeff l.b*generator l.b (l.T n i) r ≤ -(s.p (-102)*(Heat.G (l.T n i) r/l.T n i))
      by linarith only [f.strong,h,e]) (l.pos i hi)
  linarith only [a]

theorem wgt : s.B (l.M n r 1) (14) (l.weight n r) := by
  unfold Calendar.M Calendar.weight
  apply B.finite
  intro i hi
  have q := ((w.hotW hi).weight).scale (l.fee i)
  rw [abs_of_pos (w.fee i hi),← mul_assoc (l.fee i) (Heat.G _ _)] at q
  simp only [pow_one]
  exact q

theorem eval0 : s.B (l.M n r 0) (18) ((l.ej n r).val) := by
  unfold Calendar.M Calendar.ej Jet.sum
  dsimp only
  apply B.finite
  intro i hi
  have q := (((w.hotW hi).es).1).scale (l.fee i)
  rw [abs_of_pos (w.fee i hi)] at q
  simp only [pow_zero, mul_one]
  exact q

theorem eval1 : s.B (l.M n r 1) (22) ((l.ej n r).lin) := by
  unfold Calendar.M Calendar.ej Jet.sum
  dsimp only
  apply B.finite
  intro i hi
  have q := (((w.hotW hi).es).2.1).scale (l.fee i)
  rw [abs_of_pos (w.fee i hi),← mul_assoc (l.fee i) (Heat.G _ _)] at q
  simp only [pow_one]
  exact q

theorem eval2 : s.B (l.M n r 1) (-6366) ((l.ej n r).quad) := by
  unfold Calendar.M Calendar.ej Jet.sum
  dsimp only
  apply B.finite
  intro i hi
  have q := (((w.hotW hi).es).2.2).scale (l.fee i)
  rw [abs_of_pos (w.fee i hi),← mul_assoc (l.fee i) (Heat.G _ _)] at q
  simp only [pow_one]
  exact q

theorem gval2 : s.B (l.M n r 1) (-6370) ((l.gj n r).quad) := by
  unfold Calendar.M Calendar.gj Jet.sum
  dsimp only
  apply B.finite
  intro i hi
  have q := ((w.hotW hi).gs).scale (l.fee i)
  rw [abs_of_pos (w.fee i hi),← mul_assoc (l.fee i) (Heat.G _ _)] at q
  simp only [pow_one]
  exact q

theorem eps (p : ∀ i ∈ l.I, v ≤ (l.T n i)⁻¹) : v ≤ l.M n r 1/l.M n r 0 := by
  rw [le_div_iff₀ (w.Mp 0),Calendar.M,Calendar.M,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_zero,pow_one,mul_one,mul_comm v]
  exact mul_le_mul_of_nonneg_left (p i hi) (mul_pos (w.fee _ hi) (G_pos (w.time hi) r)).le
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
