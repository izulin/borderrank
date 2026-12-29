import BorderRank.TripodHeatStop

/-! From the one-step estimate to a strategy for every retained list.
Use the best subset at each state and the same mesh upper bound when
choosing a control for all admissible laws. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem widen {h ε ε' : ℝ} {d : Triple} {x : Position} {μ : Law Position}
    (est : Estimates phaseK h ε d x μ) (he : ε ≤ ε') :
    Estimates phaseK h ε' d x μ := by
  have hp : 0 ≤ phaseK := by norm_num [phaseK]
  exact ⟨est.path,
    fun i => (est.mean i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hp),
    fun i j => (est.cross i j).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he (sq_nonneg h))) hp),
    est.price.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hp),
    est.square.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hp)⟩

theorem Live.go (lo : Reserve) (step : LocalStep)
    {g : Contest} {u : ℝ} {x : Position} {I : Finset ℕ} (a : Live g u x I)
    (ht : ∀ i ∈ I, 2*g.b ≤ remaining g.Λ x i) :
    ∃ (n : ℕ) (d : Triple), 2 ≤ n ∧ n ≤ g.M ∧ u+2*n ≤ g.Λ-rate*g.R+g.C*log g.M ∧
      total d = 0 ∧ ‖d‖ ≤ 1/12 ∧
      ∀ (ε : ℝ) (μ : Law Position), 0 ≤ ε → ε ≤ 1/(g.M:ℝ)^10 →
        Estimates phaseK (n*log 2) ε d x μ →
        g.value u x ≤ μ.expect (g.value (u+n*log 2)) := by
  obtain ⟨s,hs⟩ := g.scale x
  obtain ⟨n,hn,hn',hc,h₁,h₂⟩ := a.clock lo hs
  obtain ⟨d,hd,hsmall,game⟩ := step s g.b g.Λ g.α (g.penalty u x)
    ((n:ℝ)*log 2) (1/(g.M:ℝ)^10) x I g.f (g.penalty_pos _ _)
    a.good.nonempty a.good.costs (a.active_window lo hs) ht h₁ h₂
    (by positivity) (a.inverse_time lo) a.pos
  refine ⟨n,d,hn,hn',hc,hd,hsmall,?_⟩
  intro ε μ _ he est
  rw [a.eq]
  apply game μ (widen est he) _ (g.nonneg _)
  intro z hz
  rw [← g.penalty_change]
  exact score_le a.good.nonempty a.sub hz

theorem parameters :
    ∃ B₀ C : ℝ, 10^10 ≤ B₀ ∧ 10^40 ≤ B₀^(1/6400:ℝ) ∧ 10^35*B₀ ≤ C := by
  obtain ⟨q,hq⟩ : ∃ q : ℝ, 10^40 ≤ q := ⟨_,le_rfl⟩
  have hp : 1 ≤ q := by linarith
  refine ⟨q^6400,10^35*q^6400,?_,?_,le_rfl⟩
  · exact (show (10:ℝ)^10 ≤ q by linarith).trans (le_self_pow₀ hp (by decide))
  · rw [← Real.rpow_natCast q,← Real.rpow_mul (by linarith : 0 ≤ q),
      show (↑(6400:ℕ):ℝ)*(1/6400)=1 by norm_num,rpow_one]
    exact hq

theorem strategy (lo : Reserve) (step : LocalStep) :
    ∃ B₀ C, 4 ≤ B₀ ∧ 1 ≤ C ∧ Strategy B₀ C := by
  obtain ⟨B₀,C,hb,hr,hc⟩ := parameters
  refine ⟨B₀,C,by linarith,by linarith,?_⟩
  intro J M R S f d Λ α o hd hm hΛ hs hR hf hu hw hα hα'
  let g : Contest := ⟨J,M,R,S,f,B₀,C,d,Λ,α,hb,hr,hc,hd,hm,hΛ,hs,hR,hf,hu,hw,hα,hα'⟩
  refine ⟨g.value,g.start o,g.one lo,?_⟩
  intro u x htime hpos
  obtain ⟨I,a⟩ := live htime hpos
  by_cases ht : ∀ i ∈ I, 2*g.b ≤ remaining g.Λ x i
  · exact Or.inr (a.go lo step ht)
  push Not at ht
  obtain ⟨i,hi,hi'⟩ := ht
  exact Or.inl ⟨i,a.sub hi,a.good.times i hi,by
    change remaining g.Λ x i ≤ 2*g.B₀*g.d^2
    rw [mul_assoc]
    exact hi'.le,a.stop_radius lo hi hi'.le,a.stop_fee lo hi hi'.le⟩

end BorderRank.Tripod.Capped.Heat
