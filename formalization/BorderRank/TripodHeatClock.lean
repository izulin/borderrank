import BorderRank.TripodHeatRoot

/-! Positive score bounds the lag of the realized price. This pays
for the integral clock and ensures uniform control of the mesh. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem gaussian_le {T r : ℝ} (ht : 0 < T) (hr : 0 ≤ r) : G T r ≤ 1/T :=
  div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht.le)) ht.le

namespace Live
variable {g : Contest} {u : ℝ} {x : Position} {I : Finset ℕ}
  (a : Live g u x I)
include a

theorem active_window {s : Scale} (lo : Reserve)
    (hs : g.b+radius (offset g.α x) = s.p 6400) (i : ℕ) (hi : i ∈ I) :
    Window s g.b (remaining g.Λ x i) (radius (offset g.α x)) :=
  (a.good.hot (g.penalty_pos _ _) a.pos a.sub a.eq i hi).window
    lo g.b_ge (a.good.times i hi) (radius_pos _) hs

theorem total_upper :
    baseSum I g.f (remaining g.Λ x) (radius (offset g.α x)) ≤ g.U := by
  apply le_trans (b:=∑ i ∈ I, 1/g.f i^2)
  · apply sum_le_sum
    intro i hi
    exact mul_le_of_le_one_right (by positivity)
      ((gaussian_le (a.good.tp hi) (radius_pos _)).trans
        (div_le_self zero_le_one (g.b_ge.trans (a.good.times i hi))))
  exact sum_le_sum_of_subset_of_nonneg a.sub (by intros; positivity)

theorem lag (lo : Reserve) : u ≤ depth x + log g.M := by
  have hv := (a.good.excess lo (radius_pos _) a.pos).trans
    (mul_le_mul_of_nonneg_left a.total_upper (by norm_num : (0:ℝ) ≤ 2))
  have hm := g.mp
  rw [Contest.penalty,div_le_iff₀ (by positivity)] at hv
  have h₁ : exp (-2*(depth x-u)) ≤ 2*10^8*g.M := by
    apply (mul_le_mul_iff_left₀ g.up).mp
    linarith only [hv]
  have h₂ : exp (-2*(depth x-u)) ≤ exp (log g.M + log g.M) := by
    rw [exp_add,exp_log hm]
    linarith only [h₁,mul_le_mul_of_nonneg_right g.Mbig hm.le,hm]
  linarith only [exp_le_exp.mp h₂]

theorem time_high (lo : Reserve) (i : ℕ) (hi : i ∈ I) :
    remaining g.Λ x i ≤ 9*g.M := by
  unfold remaining
  linarith only [(g.time_range (a.sub hi)).2,a.lag lo,a.time,log_le_sub_one_of_pos g.mp]

theorem inverse_time (lo : Reserve) (i : ℕ) (hi : i ∈ I) :
    1/(g.M:ℝ)^10 ≤ (remaining g.Λ x i)⁻¹ := by
  rw [← one_div]
  apply one_div_le_one_div_of_le (a.good.tp hi)
  apply (a.time_high lo _ hi).trans
  apply le_trans _ (pow_le_pow_right₀ g.ml (show 2 ≤ 10 by decide))
  linarith only [mul_le_mul_of_nonneg_right g.Mbig g.mp.le,g.mp]

theorem clock (lo : Reserve) {s : Scale}
    (hs : g.b+radius (offset g.α x) = s.p 6400) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ g.M ∧ u+2*n ≤ g.Λ-rate*g.R+g.C*log g.M ∧
       s.p 740 ≤ n*log 2 ∧ (n:ℝ)*log 2 ≤ s.p 750 := by
  obtain ⟨i,hi⟩ := a.good.nonempty
  let n := ⌈s.p 740 / log 2⌉₊
  have hp : 0 < log 2 := by linarith [log_two]
  have h₁ : s.p 740 ≤ n * log 2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (n:ℝ)*log 2 ≤ s.p 740+1 := by
    have hh : (n:ℝ) < s.p 740/log 2+1 :=
      Nat.ceil_lt_add_one (div_nonneg (s.pp _).le hp.le)
    have hh' := mul_lt_mul_of_pos_right hh hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh'
    linarith [log_two]
  have hl : 100 ≤ s.p 740 := s.big.trans
    ((s.first ▸ s.mono (show (1:ℤ) ≤ 740 by decide)) : s.q ≤ _)
  have hn : 2 ≤ n := by
    have h₃ : (2:ℝ) ≤ n := by
      linarith only [hl,h₁,mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast h₃
  have hn' : (n:ℝ) ≤ 3*s.p 740 := by
    linarith only [hl,h₂,mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hu : 10^40*s.p 740 ≤ s.p 750 := (s.grow 740).trans (s.mono (by decide))
  have ht := (s.mono (show (750:ℤ) ≤ 6300 by decide)).trans (a.active_window lo hs i hi).time
  have hm : (n:ℝ) ≤ g.M := by linarith only [ht,hu,hn',hl,a.time_high lo i hi]
  have hR := mul_le_mul_of_nonneg_left
    (show (g.R:ℝ) ≤ i by exact_mod_cast g.cut i (a.sub hi)) rate_pos.le
  have hC := le_mul_of_one_le_left (log_nonneg g.ml) (show 1 ≤ g.C by linarith [g.Cbig])
  refine ⟨n,hn,by exact_mod_cast hm,?_,h₁,by linarith only [hl,h₂,hu]⟩
  unfold remaining at ht
  linarith only [ht,hu,hn',hl,hR,hC,a.lag lo]

end Live
end BorderRank.Tripod.Capped.Heat
