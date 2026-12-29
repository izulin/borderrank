import BorderRank.TrackingPattern

/-! A fourth-moment estimate for any portion of a run, starting at
any output leg, including rounding of the gains after each split. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape
open scoped Classical
variable {γ ξ δ ρ : ℝ} {r n : ℕ} {v : Triple}

def Typical (v : Triple) (n : ℕ) (ρ : ℝ) (x y : Position) :=
  ∃ m : Triple, total m = 0 ∧ ‖m‖ ≤ ρ*√n ∧
    ‖y.gain - x.gain - gain v ((n*log 2 : ℝ) • v + m)‖ ≤ ρ

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_pos (P : Prop) : 0 ≤ mark P := by unfold mark;split <;>norm_num
theorem mark_hi (P : Prop) : mark P ≤ 1 := by unfold mark;split <;>norm_num

namespace Pattern
variable (a : Pattern v r) (x : Position)

theorem shift (n : ℕ) (u : Tracked) :
    Move.offset v (0+Move.duration (a.stream n)) u - Move.offset v 0 ⟨x,0⟩ =
    u.pos.gain - x.gain - gain v ((n*log 2 : ℝ) • v + Move.centered x u) := by
  rw [a.duration]
  funext i
  simp only [Move.offset,Move.centered,gain,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

def residual (x : Position) (n : ℕ) (v : Triple) (u : Tracked) :=
  u.pos.gain - x.gain - gain v ((n*log 2 : ℝ) • v + Move.centered x u)

theorem fourth (hn : 8*n ≤ r) :
    (Move.proxy (a.stream n) x).expect (fun u => ‖residual x n v u‖^4) ≤ 2048^4*2 := by
  have h := (a.budget n) 0 ⟨x,0⟩
  simp only [a.shift] at h
  refine (h.fourth (fun _ => norm_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have pr : 0 < (r:ℝ) := by exact_mod_cast a.pos
  have le : 8*(n:ℝ) ≤ r := by exact_mod_cast hn
  exact (Law.exp_small (by positivity)
    (by field_simp;linarith)).trans (by field_simp;linarith)

theorem noise (hn : 1 ≤ n) :
    (Move.proxy (a.stream n) x).expect (fun u => ‖u.M‖^4) ≤ 21*n^2 := by
  refine (Move.proxy_fourth _ _).trans ?_
  rw [a.duration]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have b : (n:ℝ)*log 2 ≤ n := mul_le_of_le_one_right (by positivity) Clock.logtwo.2
  have t : 0 ≤ log 2 := by linarith [Clock.logtwo.1]
  nlinarith only [b,pow_le_pow_left₀ (by positivity) b 2,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

theorem miss (hn : 1 ≤ n) (nt : 8*n ≤ r) (pd : 0 < δ)
    (err : (n:ℝ)*r*δ ≤ 1) (hr : 4 ≤ ρ) :
    (a.law δ n x).expect (fun y => mark (¬ Typical v n ρ x y)) ≤
      (10000/ρ)^4 := by
  have pr : 0 < ρ := by linarith
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn' := zero_lt_one.trans_le pn
  let feasible (y : Position) := ∃ m : Triple, total m = 0 ∧ ‖m‖ ≤ ρ*√n ∧
    ‖y.gain-x.gain-gain v ((n*log 2:ℝ) • v + m)‖ ≤ ρ/2
  have step : (a.law δ n x).expect (fun y => mark (¬ Typical v n ρ x y)) ≤
      (Move.run (a.stream n) x).expect (fun y => mark (¬ feasible y)) := by
    apply Move.compare pd (e := 0) ⟨rfl,by simp⟩
    intro y z near _
    by_cases h : feasible z
    · have hz := near.2
      rw [zero_add,a.length,Nat.cast_mul] at hz
      obtain ⟨m,hm,nm,fit⟩ := h
      have hy : Typical v n ρ x y := by
        refine ⟨m,hm,nm,?_⟩
        refine (norm_sub_le_norm_sub_add_norm_sub _ (z.gain-x.gain) _).trans ?_
        rw [sub_sub_sub_cancel_right]
        linarith
      exact (by simp [mark,hy] : mark (¬ Typical v n ρ x y) ≤ 0).trans (mark_pos _)
    simpa [mark,h] using mark_hi (¬ Typical v n ρ x y)
  let μ := Move.proxy (a.stream n) x
  have ht : μ.All (fun u => total u.M = 0) := Move.walk_centered _ _ (by simp [total])
  have b : μ.expect (fun u => mark (¬ feasible u.pos)) ≤
      μ.expect (fun u => 16*‖u.M‖^4 / n^2 / ρ^4 + 16*‖residual x n v u‖^4 / ρ^4) := by
    apply Law.mono_on ht
    intro u hu
    by_cases h₁ : ‖u.M‖ ≤ ρ*√n/2
    · by_cases h₂ : ‖residual x n v u‖ ≤ ρ/2
      · have good : feasible u.pos := by
          refine ⟨Move.centered x u,Move.centered_total x u hu,?_,h₂⟩
          unfold Move.centered
          have p : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr pn
          linarith only [norm_sub_le u.M (Move.unit u.pos.out-Move.unit x.out),
            norm_sub_le (Move.unit u.pos.out) (Move.unit x.out),Move.unit_le u.pos.out,
            Move.unit_le x.out,h₁,mul_le_mul hr p (by norm_num) pr.le]
        simp only [mark,good,not_true_eq_false,ite_false]
        positivity
      refine (mark_hi _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [le_div_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (by positivity) (le_of_not_ge h₂) 4]
    refine (mark_hi _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    have l := pow_le_pow_left₀ (by positivity) (le_of_not_ge h₁) 4
    rw [div_pow,mul_pow,show √(n:ℝ)^4 = (n:ℝ)^2 by
      rw [show 4=2*2 by rfl,pow_mul,sq_sqrt pn'.le]] at l
    linarith only [l]
  have eq : μ.expect (fun u => mark (¬ feasible u.pos)) =
      (Move.run (a.stream n) x).expect (fun y => mark (¬ feasible y)) :=
    Move.project _ _ (fun y => mark (¬ feasible y))
  rw [← eq] at step
  rw [Law.expect_add,Law.expect_div,Law.expect_div,Law.expect_mul,Law.expect_div,Law.expect_mul] at b
  apply (step.trans b).trans
  have c : 16 * μ.expect (fun u => ‖u.M‖^4) / n^2 ≤ 16*21 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [a.noise x hn]
  rw [← add_div,div_pow,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [c,a.fourth x nt]

end Pattern
end BorderRank.Tracking
