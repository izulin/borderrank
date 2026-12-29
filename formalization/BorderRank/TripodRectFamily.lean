import BorderRank.TripodRectRescue

/-! From the terminal rule and rectangular strategy to actual tensor yields. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w U : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}


namespace Frame

variable (f : Frame g h L w B₀ C d)
include f
theorem family (s : Contact K h) (li : ∀ j, s.Li j)
    (kpt : Saved L B₀ C d J M (fee K g w) S) (v : Stop.Histogram g (meshSlots M))
    (fill : Fill.{u} L U) (game : Policy B₀ C w U g) (hΛ : Λ = (8+w)*M+w*J)
    (hk : Funded C Λ (normalizer M d (fee K g w) S) 0 ⌈L⌉₊ M k)
    (o : Leg) (hα : 0 ≤ α) (hα' : α ≤ √(M:ℝ)) :
    Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens k) ⟨o,0⟩ (exp (Λ-5)) := by
  obtain ⟨F,hF,hF',rule⟩ := game J M (cutoff (reserve L C) M) S (fee K g w) d Λ α o
    f.scale (f.active kpt).large hΛ kpt.sub kpt.cut kpt.costs kpt.floor kpt.localBound hα hα'
  let P := exp (Λ-3)/2
  have hp : 0 ≤ P := by unfold P; positivity
  let cap := goal h Λ (width L B₀ C*d) α
  have hm := kpt.many
  have game (l : ℕ) (u : ℝ) (hu : 0 ≤ u) (x : Position)
      (fund : Funded C Λ (normalizer M d (fee K g w) S) u ⌈L⌉₊ M l) :
      Stop.Yield s cap 0 (v.lens l) x (P*F u x) := by
    induction l using Nat.strong_induction_on generalizing x u with
    | h l ih =>
      by_cases hx : 0 < F u x
      · rcases rule u x hu hx with (stop|rescue)|step
        · obtain ⟨i,hi,h₁,h₂,h₃,h₄⟩ := stop
          exact (f.pay_stop s li kpt v hi fund h₁ h₂ h₃ h₄).weaken
            (mul_le_of_le_one_right hp (hF' u x))
        · obtain ⟨i,_,ht,htd,hz⟩ := rescue
          exact (f.rescue s kpt v fund fill ht htd hz).weaken
            (mul_le_of_le_one_right hp (hF' u x))
        obtain ⟨n,b,hn,hn',ht,hb,hb',hnext⟩ := step
        have hl := f.enough fund (by omega) ht
        obtain ⟨as,hready,hest⟩ := f.phase_at kpt v hn hn' (l-n) hb hb'
        rw [Nat.add_sub_of_le hl] at hready
        have hfund : Funded C Λ (normalizer M d (fee K g w) S) (u+duration n) ⌈L⌉₊ M (l-n) := by
          apply Funded.next
          rw [Nat.add_sub_of_le hl]
          exact fund
        have htime : 0 ≤ u+duration n := by linarith [(time_bounds hn hn').1]
        let f := fun y => P*F (u+duration n) y
        have all (μ : Law Position) : μ.All (fun y => Stop.Yield s cap 0 (v.lens (l-n)) y (f y)) := by
          induction μ with
          | pure y => exact ih (l-n) (by omega) _ htime y hfund
          | split _ _ _ _ _ hl hr => exact ⟨hl,hr⟩
        apply Stop.Yield.weaken (Stop.run li hready f (all _))
        unfold f
        rw [Law.expect_mul]
        exact mul_le_mul_of_nonneg_left
          (hnext _ _ (slack_nonneg M n) (slack_bound (by omega) hn') (hest x) (forward g as x)) hp
      · exact (Stop.miss s cap 0 _ _).weaken (mul_nonpos_of_nonneg_of_nonpos hp (not_lt.mp hx))
  apply Stop.Yield.weaken (game k 0 le_rfl ⟨o,0⟩ hk)
  have he : 4 ≤ exp 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,show (2:ℝ) = 1+1 by norm_num,exp_add]
    exact mul_le_mul (add_one_le_exp 1) (add_one_le_exp 1) (by norm_num) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hF hp)
  unfold P
  rw [show Λ-3 = Λ-5+2 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (Λ-5)).le]

theorem get_level (kpt : Saved L B₀ C d J M H S) (hΛ : Λ = (8+w)*M+w*J) :
    ∃ k, Funded C Λ (normalizer M d H S) 0 ⌈L⌉₊ M k ∧
      (each M k:ℝ) ≤ 2*required (reserve L C) Λ (normalizer M d H S) ⌈L⌉₊ := by
  let U := Λ-horizon 0 M
  have h₁ : 1 ≤ exp U := by
    rw [one_le_exp_iff]
    unfold U horizon
    push_cast
    linarith only [hΛ,mul_nonneg f.fast.le (Nat.cast_nonneg (α:=ℝ) M),
      mul_nonneg f.fast.le (Nat.cast_nonneg (α:=ℝ) J)]
  have ha := Nat.ceil_pos.mpr f.pos
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ kpt.normalizer_ge
  obtain ⟨k,hk,hk',_⟩ := target_level kpt.many ha kpt.bound h₂ 0
  have he : required (reserve L C) (horizon 0 M) (exp U * normalizer M d H S) ⌈L⌉₊ =
      required (reserve L C) Λ (normalizer M d H S) ⌈L⌉₊ := by
    unfold required U
    rw [exp_sub]
    field_simp
  rw [he] at hk hk'
  have hl : required C Λ (normalizer M d H S) ⌈L⌉₊ ≤ each M k := by
    apply le_trans _ hk
    have hp : 0 ≤ normalizer M d H S := by linarith [kpt.normalizer_ge]
    unfold required
    gcongr
    exact f.reserve_ge
  refine ⟨k,⟨by simpa using hl,?_⟩,hk'⟩
  have h₃ : exp Λ ≤ each M k := by
    have hu : 1 ≤ 2*C*(⌈L⌉₊:ℝ) := one_le_mul_of_one_le_of_one_le
      (by linarith [f.bound]) (by exact_mod_cast ha)
    apply le_trans _ hl
    exact (le_mul_of_one_le_left (exp_pos _).le hu).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (exp_pos _).le) kpt.normalizer_ge)
  have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := kpt.many;omega)
  rw [← exp_le_exp,add_zero,exp_add,← show ((14:ℕ):ℝ)=14 by norm_num,exp_nat_mul,exp_log hM,
    ← each_cast]
  exact h₃

end Frame
end BorderRank.Tripod.Capped.Rect
