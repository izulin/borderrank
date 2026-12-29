import BorderRank.FlowEndpoint

/-! Elapsed time in the game. Before a stop the lag is logarithmic,
and a whole phase at the current radius fits into the remaining time. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}
namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem lag (e : ¬g.emergencyAt u x i) :
    u ≤ g.t x + g.C*log g.M := by
  have m := g.mp
  have h : log ((g.M:ℝ)^2/g.sumW) ≤ 2*log g.M := by
    have v := log_le_log (div_pos (pow_pos m 2) g.ss)
      (div_le_self (sq_nonneg _) g.weight)
    rw [log_pow] at v
    norm_num at v
    exact v
  have z := a.logT.trans (log_le_log (a.tp a.mem) (a.max_time a.mem))
  rw [log_pow] at z
  norm_num at z
  have t : 1 ≤ log g.M := by
    rw [le_log_iff_exp_le m]
    linarith only [short_exp (show (1:ℝ) ≤ 8 by norm_num),g.margin,g.big]
  have c : 10^50*g.W*log g.M ≤ g.C*log g.M :=
    mul_le_mul_of_nonneg_right g.cg (zero_le_one.trans t)
  linarith only [a.positive_log,log_nonpos a.mp.le a.upper,a.small_tax,a.restrained e,h,z,
    c,g.toConstants.one,t,le_mul_of_one_le_left (zero_le_one.trans t) g.toConstants.one,
    le_mul_of_one_le_right g.wp.le t]

theorem inverse (j : ℕ) (h : j ∈ I) : 1/(g.M:ℝ)^10 ≤ (g.T x j)⁻¹ := by
  rw [← one_div]
  apply one_div_le_one_div_of_le (a.tp h)
  exact (a.max_time h).trans (pow_le_pow_right₀ g.ml (by decide))

theorem clock (e : ¬g.emergencyAt u x i) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ g.M ∧ u+2*n ≤ g.Λ-g.w*g.R+g.C*log g.M ∧
       (g.s x).p 740 ≤ n*log 2 ∧ (n:ℝ)*log 2 ≤ (g.s x).p 750 := by
  let s := g.s x
  let n := ⌈s.p 740 / log 2⌉₊
  have hp : 0 < log 2 := by linarith [Heat.log_two]
  have h₁ : s.p 740 ≤ n * log 2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (n:ℝ)*log 2 ≤ s.p 740+1 := by
    have hh : (n:ℝ) < s.p 740/log 2+1 :=
      Nat.ceil_lt_add_one (div_nonneg (s.pp _).le hp.le)
    have hh' := mul_lt_mul_of_pos_right hh hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh'
    linarith only [hh',Heat.log_two]
  have hl : 100 ≤ s.p 740 := s.big.trans
    ((s.first ▸ s.mono (show (1:ℤ) ≤ 740 by decide)) : s.q ≤ _)
  have hn : 2 ≤ n := by
    have h₃ : (2:ℝ) ≤ n := by
      linarith only [hl,h₁,mul_le_mul_of_nonneg_left Heat.log_two.2 (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast h₃
  have hn' : (n:ℝ) ≤ 3*s.p 740 := by
    linarith only [hl,h₂,mul_le_mul_of_nonneg_left Heat.log_two.1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hu : 10^40*s.p 740 ≤ s.p 750 := (s.grow 740).trans (s.mono (by decide))
  have ht := (s.mono (show (750:ℤ) ≤ 6399 by decide)).trans (a.win e)
  have hm : (n:ℝ) ≤ g.M := by
    apply le_of_sq_le_sq _ g.mp.le
    have y := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 2
    rw [mul_pow,sq (s.p _),s.product] at y
    have z := (s.grow (740+740)).trans (s.mono (show (740:ℤ)+740+1 ≤ 6399 by decide))
    linarith only [z,y,s.pp (740+740),a.max_time a.mem,a.win e]
  have hR := mul_le_mul_of_nonneg_left
    (show (g.R:ℝ) ≤ i by exact_mod_cast g.cut i a.belongs) g.drift.le
  refine ⟨n,hn,by exact_mod_cast hm,?_,h₁,by linarith only [hl,h₂,hu]⟩
  have t := a.phase_end.2.2
  unfold Board.remain Board.due at t
  linarith only [t,ht,hu,hn',hl,hR,a.lag e]

end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
