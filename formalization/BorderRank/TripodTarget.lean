import BorderRank.TripodFunding

/-! Converting the scalar stopping strategy into the entire finite family
used in the capped estimate. The induction parameter is the number of
halvings left on the common integral mesh. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {B₀ C d B Λ α : ℝ} {J M k a : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}
  {m : ℕ → ℕ} {x : Position}

theorem play_family (s : Kept B₀ C d J M H S) (hc' : charge B₀ C ≤ B)
    (ha : 1 ≤ a) (h : Strategy B₀ C)
    (hs : ∀ i ∈ Ico J (J+M), (m i:ℝ) ≤ 2*a*exp (rate*i)*H i)
    (hΛ : Λ = 8*M+rate*J)
    (hk : Funded C Λ (normalizer M d H S) 0 a M k)
    (o : Leg) (hα : 0 ≤ α) (hα' : α ≤ √(M:ℝ)) :
    Play J M m (goal (Λ-5) (B*d) α) (profile M k) ⟨o,0⟩ (exp (Λ-5)) := by
  obtain ⟨F,hF,hF',rule⟩ := h J M (cutoff C M) S H d Λ α o s.scale s.large hΛ s.sub s.cut
    s.costs s.floor s.localBound hα hα'
  let P := exp (Λ-3)/2
  have hp : 0 ≤ P := by unfold P; positivity
  let cap := goal (Λ-5) (B*d) α
  have hm := s.many
  have game (l : ℕ) (u : ℝ) (hu : 0 ≤ u) (x : Position)
      (fund : Funded C Λ (normalizer M d H S) u a M l) :
      Play J M m cap (profile M l) x (P*F u x) := by
    induction l using Nat.strong_induction_on generalizing x u with
    | h l ih =>
      by_cases hx : 0 < F u x
      · rcases rule u x hu hx with stop|step
        · obtain ⟨i,hi,h₁,h₂,h₃,h₄⟩ := stop
          apply Play.weaken (mul_le_of_le_one_right hp (hF' u x))
          exact stop_play s hc' ha hi fund (hs i (s.sub hi)) h₁ h₂ h₃ h₄
        obtain ⟨n,b,hn,hn',ht,hb,hb',hnext⟩ := step
        have hl := fund.enough s.bound (by omega) ht
        obtain ⟨as,hready,hest⟩ := fixed_phase hm hn hn' (l-n) hb hb'
        rw [Nat.add_sub_of_le hl] at hready
        have hfund : Funded C Λ (normalizer M d H S) (u+duration n) a M (l-n) := by
          apply Funded.next
          rw [Nat.add_sub_of_le hl]
          exact fund
        have htime : 0 ≤ u+duration n := by linarith [(time_bounds hn hn').1]
        let f := fun y => P*F (u+duration n) y
        have all (μ : Law Position) : μ.All (fun y => Play J M m cap (profile M (l-n)) y (f y)) := by
          induction μ with
          | pure y => exact ih (l-n) (by omega) _ htime y hfund
          | split _ _ _ _ _ hl hr => exact ⟨hl,hr⟩
        apply Play.weaken _ (hready.play f (all _))
        unfold f
        rw [Law.expect_mul]
        exact mul_le_mul_of_nonneg_left
          (hnext _ _ (slack_nonneg M n) (slack_bound (by omega) hn') (hest x)) hp
      · exact Play.weaken (mul_nonpos_of_nonneg_of_nonpos hp (not_lt.mp hx)) (Play.miss _ _)
  apply Play.weaken _ (game k 0 le_rfl ⟨o,0⟩ hk)
  have he : 4 ≤ exp 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,show (2:ℝ) = 1+1 by norm_num,exp_add]
    exact mul_le_mul (add_one_le_exp 1) (add_one_le_exp 1) (by norm_num) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hF hp)
  unfold P
  rw [show Λ-3 = Λ-5+2 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (Λ-5)).le]

/-- The square strategy implies a simultaneous set of plays, with the
initial polynomial and output leg independent of the target parameter. -/
theorem targeting {B₀ C : ℝ} (hb : 4 ≤ B₀) (hc : 1 ≤ C) (h : Strategy B₀ C) :
    ∃ B, 1 ≤ B ∧ Targeting B := by
  let B := max (charge B₀ C) (1024*C^2*(exp 5)^2)
  have h₁ : charge B₀ C ≤ B := le_max_left _ _
  have h₂ : 1024*C^2*(exp 5)^2 ≤ B := le_max_right _ _
  have h₃ : 1 ≤ B := by
    linarith only [h₁,charge_ge hb hc,mul_le_mul hb hc zero_le_one (by linarith : 0 ≤ B₀)]
  refine ⟨B,h₃,?_⟩
  intro d J M a H m hd _ hm ha hh hs large
  obtain ⟨S,s⟩ := keep hb hc hd hm hh h₁ large
  obtain ⟨k,need,cost,len⟩ := target_level s.many ha hc s.normalizer_ge J
  have hk : Funded C (horizon J M) (normalizer M d H S) 0 a M k :=
    ⟨by simpa using need,by simpa using len⟩
  exact ⟨3*each M k+1,profile M k,0,horizon J M-5,by omega,(profile_sum M k).le,
    (horizon_bounds s.many J).1,fun _ hα hα' => play_family s h₁ ha h hs rfl hk 0 hα hα',
    initial_bound s h₂ cost⟩

end BorderRank.Tripod.Capped
