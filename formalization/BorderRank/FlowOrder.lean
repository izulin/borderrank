import BorderRank.FlowPolicyTime

/-! One truncation order works for all live states. It is fixed before
maximizing, so the potential retains the same correction after each move. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Live
variable (a : Live g K u x I)
include a

theorem scale_bound : (g.s x).q ≤ (g.M:ℝ)^2 := by
  obtain ⟨i,h⟩ := a.good.1
  rw [← Scale.first]
  exact ((g.s x).mono (by decide : (1:ℤ) ≤ 6397)).trans ((a.low h).trans (a.max_time h))

theorem r_bound : g.r x ≤ (g.M:ℝ)^4 := by
  obtain ⟨i,h⟩ := a.good.1
  have q := pow_le_pow_left₀ ((g.s x).pp _).le ((a.low h).trans (a.max_time h)) 2
  rw [sq ((g.s x).p _),(g.s x).product,← pow_mul] at q
  apply le_trans _ q
  exact (show g.r x ≤ (g.s x).p 6400 by linarith only [g.scale x,g.bg]).trans
    ((g.s x).mono (by decide))

theorem truncation (h : i ∈ I) :
    ((g.M:ℝ)^2)^(-8000:ℤ) *
      (g.fee i*(exp (-(g.M:ℝ)^4)/(g.M:ℝ)^2)*((g.M:ℝ)^2)⁻¹) ≤
    (g.s x).p (-8000)*a.l.M (g.n x) (g.r x) 1 := by
  have p := a.tp h
  have f := g.fee_pos (a.sub h)
  have t := a.max_time h
  have v : 0 < (g.M:ℝ)^2 := p.trans_le t
  have z : g.r x/g.T x i ≤ (g.M:ℝ)^4 :=
    (div_le_self (g.radius x) (by linarith only [a.bp h,g.bg])).trans a.r_bound
  have e : exp (-(g.M:ℝ)^4)/(g.M:ℝ)^2 ≤ Heat.G (g.T x i) (g.r x) := by
    rw [Heat.G,neg_div]
    exact (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg z)) v.le).trans
      (div_le_div_of_nonneg_left (exp_pos _).le p t)
  apply mul_le_mul _ _ (by positivity) ((g.s x).pp _).le
  · rw [Scale.p,zpow_neg,zpow_neg]
    exact inv_anti₀ (zpow_pos (g.s x).pos _) (zpow_le_zpow_left₀ (by decide) (g.s x).pos.le
      a.scale_bound)
  rw [Calendar.M]
  apply le_trans _ (single_le_sum (f:=fun j =>
    a.l.fee j*Heat.G (a.l.T (g.n x) j) (g.r x)*((a.l.T (g.n x) j)⁻¹)^1)
    (fun j hj => mul_nonneg (mul_nonneg (a.costs _ hj).le (G_pos (a.tp hj) _).le)
      (pow_nonneg (inv_pos.mpr (a.tp hj)).le _)) (show i ∈ a.l.I from h))
  rw [pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left e f.le) (inv_anti₀ p t)
    (inv_pos.mpr v).le (mul_pos f (G_pos p _)).le

end Live
namespace Board
variable (g : Board)
def order (K : ℕ) := ∀ {u x I}, ∀ a : Live g K u x I,
  1/((K:ℝ)+1) ≤ (g.s x).p (-8000)*a.l.M (g.n x) (g.r x) 1

theorem hasOrder : ∃ K, g.order K := by
  obtain ⟨j,hj,m⟩ := exists_min_image g.S g.fee g.sp
  let y := ((g.M:ℝ)^2)^(-8000:ℤ) *
      (g.fee j*(exp (-(g.M:ℝ)^4)/(g.M:ℝ)^2)*((g.M:ℝ)^2)⁻¹)
  have hp := g.mp
  have f := g.fee_pos hj
  have p : 0 < y := by unfold y;positivity
  obtain ⟨K,hK⟩ := exists_nat_ge (1/y)
  refine ⟨K,?_⟩
  intro u x I a
  obtain ⟨i,h⟩ := a.good.1
  have l : 1/((K:ℝ)+1) ≤ y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ p).mp hK,p]
  apply le_trans l
  apply le_trans _ (a.truncation h)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (m i (a.sub h)) (by positivity)) (by positivity)) (by positivity)
end Board
end BorderRank.Tripod.Capped.Rect.HeatFlow
