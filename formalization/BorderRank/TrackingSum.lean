import BorderRank.TrackingYield
import BorderRank.TrackingLocalized

/-! Converting the reward of a translated window into a bound on its
sum of reciprocals. The descending search ends one site above J. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Tripod Tripod.Sharing Finset
open scoped Classical
universe u
variable {F : Type u} [Field F] {α Q : ℝ} {M d J B : ℕ} {b : ℕ → ℕ}

theorem Block.step_profile (p : Block α M) (B : ℕ) :
    step α M B ≤ (2*spacing * profile α M B) * √M := by
  have pp := spacing_pos
  have pm : 0 < (M:ℝ) := by exact_mod_cast p.large
  have sq := sqrt_pos.mpr pm
  have h₁ : spread α M ≤ 2 * (1/(1+scale α M))*√M := by
    have ps : 1 ≤ scale α M := one_le_rpow (by exact_mod_cast p.large) (sub_nonneg.mpr p.lower.le)
    rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    linarith only [p.scale_identity,p.spread_le]
  have h₂ : √(log B) = √(log B/M)*√M := by
    rw [sqrt_div (log_natCast_nonneg B),div_mul_cancel₀ _ sq.ne']
  unfold step profile
  linarith only [mul_le_mul_of_nonneg_left h₁ pp.le,congrArg (fun t => spacing*t) h₂,
      mul_nonneg pp.le (sqrt_nonneg (log B))]

def conversion (α Q : ℝ) (d : ℕ) :=
  efficiency (finalCost Q d) (2*d) * Terrain.proportion ((1-α)/4) d

theorem conversion_pos (hb : α < 1) (hp : 1 ≤ Q) (d : ℕ) :
    0 < conversion α Q d :=
  mul_pos (eff_pos (finalCost_pos hp d) _) (Terrain.proportion_pos (by linarith) _)

def constant (α Q : ℝ) (d : ℕ) :=
  exp 2 * (1+48*labelFactor) * (2*spacing) * relative d / conversion α Q d

theorem constant_pos (hb : α < 1) (hp : 1 ≤ Q) (d : ℕ) :
    0 < constant α Q d := by
  have := conversion_pos hb hp d
  have := spacing_pos
  have := labelFactor_pos
  unfold constant relative
  positivity

namespace Region
variable (w : Region F α M d J b)

theorem reindex :
    ∑ j ∈ Ico J (J+w.a.count), ratio F α (j+1) (b (j+1)) ≤
      exp 2 * w.terrain.total 0 w.a.R := by
  let f j := ratio F α (j+1) (b (j+1))
  have e : ∑ i ∈ Ico 0 w.a.count, f (J+(w.a.count-1-i)) =
      ∑ j ∈ Ico J (J+w.a.count), f j := by
    refine sum_bij (fun i _ => J+(w.a.count-1-i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i hi j hj e
      simp only [mem_Ico] at hi hj
      omega
    · intro j hj
      rw [mem_Ico] at hj
      exact ⟨w.a.count-1-(j-J),mem_Ico.mpr (by omega),by omega⟩
  change ∑ j ∈ Ico J (J+w.a.count),f j ≤ _
  rw [← e,Terrain.total,zero_add,mul_sum]
  apply sum_le_sum
  intro i hi
  have h : i < w.a.count := (mem_Ico.mp hi).2
  unfold f
  rw [show J+(w.a.count-1-i)+1=w.idx i by unfold idx;omega]
  exact plain_compares (w.a.block.arms w.lo) (w.a.block.at_most_one w.lo w.hi)
    F w.a.block w.lo w.hi (Nat.le_add_right ..)
      (by unfold idx;have := w.a.fewer;omega) rfl

theorem estimate [Infinite F]
    (li : ∀ i, w.contact.Li i)
    (pb : 1 ≤ B) (bb : ∀ i, b i ≤ B)
    (big : (d:ℝ) ≤ w.a.k) (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2))
    (hD : finalCost Q d ≤ M) (hc : CheapStart M (2*d) (finalCost Q d)) :
    ∑ j ∈ Ico J (J+w.a.count), ratio F α (j+1) (b (j+1)) ≤
      (constant α Q d * profile α M B) * w.a.count := by
  have h := w.reward_bounds li pb bb big hp thin hD hc
  have pk : 0 < (w.a.k:ℝ) := by exact_mod_cast w.a.kpos
  have h' := mul_le_mul_of_nonneg_right h pk.le
  have c : conversion α Q d * w.terrain.total 0 w.a.R ≤
      step α M B * (1+48*labelFactor) * w.a.k := by
    apply le_trans _ h'
    unfold conversion
    field_simp
    exact le_rfl
  have p := conversion_pos w.a.block.upper hp d
  have pp := profile_nonneg α M B
  have := labelFactor_pos
  have := spacing_pos
  have z : step α M B ≤ (2*spacing * profile α M B) * (relative d * w.a.R) :=
    (w.a.block.step_profile B).trans (mul_le_mul_of_nonneg_left w.a.comparable (by positivity))
  apply w.reindex.trans
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left c (exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (by positivity)) pk.le) (exp_pos _).le)
  unfold constant Levels.count
  push_cast
  field_simp
  exact le_rfl

end Region
end BorderRank.Tracking
