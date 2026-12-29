import BorderRank.FlowSuccessor

/-! The full set of deadlines gives a fixed positive value at the
initial point, uniformly in the prescribed displacement. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Board
variable (g : Board) (K : ℕ) (o : Fin 3)
def origin (o : Fin 3) : Position := ⟨o,0⟩
def all := g.calendar K g.S (subset_refl _)
theorem zero : g.t (origin o) = 0 := by simp [origin,t,depth,dot]
theorem initial_radius : g.r (origin o) ≤ 100*g.L*g.M :=
  start_radius g.g o g.interior g.lge g.ml g.low g.high

theorem all_ready : g.eligible (origin o) g.S := by
  refine ⟨g.sp,(g.zero o).ge,fun i hi => ?_⟩
  have lo := (g.time hi).1
  have p : g.T (origin o) i = g.due i := by simp [T,n,g.zero o]
  rw [p]
  refine ⟨by linarith only [lo,g.margin,g.bg],?_⟩
  let s := g.s (origin o)
  have h : g.b + g.r (origin o) ≤ (s.q:ℝ)*g.M := by
    have m : 100*g.L+1 ≤ s.q := by linarith [g.broad (origin o),g.span,g.large]
    linarith only [mul_le_mul_of_nonneg_right m g.mp.le,g.initial_radius o,g.margin,g.bg]
  have z : s.p 6397 ≤ g.M := by
    apply le_of_mul_le_mul_left _ s.pos
    rw [show s.q*s.p 6397=s.p 6398 by rw [← s.first,s.product]; rfl]
    exact (s.mono (by decide : (6398:ℤ) ≤ 6400)).trans ((g.scale _).symm.le.trans h)
  linarith only [z,lo,g.mp]

theorem at_zero : (g.all K).active (0:ℕ) := by
  intro i h
  change g.b ≤ g.due i - ↑(0:ℕ)
  rw [Nat.cast_zero]
  linarith only [g.bg,g.margin,(g.time h).1]

theorem root_price (r : ℝ) (hr : 0 ≤ r) (h : r ≤ 100*g.L*g.M) :
    (g.all K).e 0 r ≤ g.W*(g.all K).M (0:ℕ) r 0 := by
  rw [Calendar.e,Calendar.mass_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Calendar.mass,mul_left_comm g.W]
  apply mul_le_mul_of_nonneg_left _ ((g.all K).pos _ hi)
  let t := (g.all K).T (0:ℕ) i
  have e : t = g.due i := by unfold t Calendar.T; rw [Nat.cast_zero,sub_zero];rfl
  have p : 0 < t := (g.at_zero K).tp hi
  have z : r/t ≤ 100*g.L := by
    rw [div_le_iff₀ p]
    exact h.trans (mul_le_mul_of_nonneg_left
      (by linarith only [e,(g.time hi).1,g.mp]) (by linarith [g.lge]))
  have b := zero_lt_one.trans_le g.bg
  have v : E g.b t r ≤ decay t*Heat.H t r := by
    have := dec_pos p
    have := dec_pos (add_pos_of_pos_of_nonneg b hr)
    have := Heat.G_pos p r
    have := Apos
    unfold E
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (dec_pos p).le)
  apply (mul_le_mul_of_nonneg_left v (coeff_pos b).le).trans
  rw [wide_ratio p,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Heat.G_pos p r).le
  have d := coeff_high b (show g.b ≤ t by linarith only [e,(g.time hi).1,g.margin,g.bg])
  exact (mul_le_mul d ((exp_le_exp.mpr (show r/t/2 ≤ 100*g.L by linarith [g.lge])).trans
    g.expCost) (exp_pos _).le (by norm_num)).trans (by linarith [g.wp])

theorem root_mass (r : ℝ) (h : r ≤ 100*g.L*g.M) :
    1/g.W^2 ≤ (g.M:ℝ)^2/g.sumW*(g.all K).M (0:ℕ) r 0 := by
  have p := g.mp
  have c := g.wp
  have s := g.ss
  have y : g.sumW/(g.W^2*(g.M:ℝ)^2) ≤ (g.all K).M (0:ℕ) r 0 := by
    rw [Calendar.mass_sum,sumW,sum_div]
    apply sum_le_sum
    intro i hi
    change 1/g.f i^2/(g.W^2*(g.M:ℝ)^2) ≤ g.fee i*Heat.G (g.due i-↑(0:ℕ)) r
    rw [Nat.cast_zero,sub_zero]
    have ht := g.time hi
    have tp : 0 < g.due i := by linarith
    have a : r/g.due i ≤ 100*g.L := by
      rw [div_le_iff₀ tp]
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith [g.lge]))
    have j := (exp_le_exp.mpr a).trans g.expCost
    have v : g.due i ≤ g.W*g.M :=
      ht.2.trans (mul_le_mul_of_nonneg_right (by linarith [g.span,g.lge]) p.le)
    have m : 1/(g.W^2*g.M) ≤ Heat.G (g.due i) r := by
      rw [Heat.G,neg_div,exp_neg,← one_div,div_div]
      exact one_div_le_one_div_of_le (by positivity)
        ((mul_le_mul j v tp.le c.le).trans_eq (by ring))
    have fp := zero_lt_one.trans_le (g.fees i hi)
    exact le_trans (le_of_eq (by unfold fee;field_simp)) (mul_le_mul_of_nonneg_left m (g.fee_pos hi).le)
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left y (by positivity))

theorem start : 1/2 ≤ g.best K 0 (origin o) := by
  let r := g.r (origin o)
  let z := g.a (origin o)
  let l := g.all K
  let m := l.M (0:ℕ) r 0
  have p := g.mp
  have c := g.wp
  have s := g.ss
  have h : 0 ≤ r := g.radius _
  have h' : r ≤ 100*g.L*g.M := g.initial_radius _
  have a : 0 < m := Calendar.mass_pos (g.at_zero K) g.sp (fun _ hi => g.fee_pos hi) _
  have b : -2*g.W ≤ log ((g.M:ℝ)^2/g.sumW)+log m := by
    have y := log_le_log (by positivity) (g.root_mass K r h')
    rw [log_mul (by positivity) (show (g.all K).M (0:ℕ) r 0 ≠ 0 from a.ne'),
      one_div,log_inv,log_pow] at y
    rw [show ((2:ℕ):ℝ)=2 by norm_num] at y
    change -(2*log g.W) ≤ log ((g.M:ℝ)^2/g.sumW)+log m at y
    linarith only [y,log_le_sub_one_of_pos c]
  have e : l.tax 0 r z ≤ 11*g.W := by
    have y : |l.P 0 0 (0:ℕ) r| ≤ m/g.M := Calendar.Psmall (g.at_zero K) h p
      (fun _ hi => by change (g.M:ℝ) ≤ g.due _ - ↑(0:ℕ);rw [Nat.cast_zero];linarith only [p,(g.time hi).1])
    have u : |z| ≤ 10*g.W*g.M :=
      (g.skew_bound _).trans (by linarith only [h',mul_le_mul_of_nonneg_right g.span p.le])
    have v := mul_le_mul u y (abs_nonneg _) (by positivity)
    rw [← abs_mul,show 10*g.W*g.M*(m/g.M)=10*g.W*m by field_simp] at v
    unfold Calendar.tax
    rw [div_le_iff₀ a]
    linarith only [(abs_le.mp v).2,g.root_price K r h h']
  apply le_trans _ (g.below (subset_refl _) (g.all_ready o))
  change 1/2 ≤ Calendar.χ ((g.normalization+g.t (origin o)-0+
    l.value (g.n (origin o)) r z)/10^20)
  rw [n,g.zero,Nat.floor_zero]
  have high : 2 ≤ (g.normalization+0-0+l.value 0 r z)/10^20 := by
    change 2 ≤ (log ((g.M:ℝ)^2/g.sumW)/2 + 10^5*g.W+0-0+(log m/2-l.tax 0 r z))/10^20
    linarith only [b,e,g.large]
  rw [Calendar.χ,ite_eq_left (by linarith only [high])]
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) high]
end Board
end BorderRank.Tripod.Capped.Rect.HeatFlow
