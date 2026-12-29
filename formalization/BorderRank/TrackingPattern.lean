import BorderRank.TrackingTilt
import BorderRank.TrackingDirection

/-! A deterministic list of targets is repeated in all the halvings of
one run. Every consecutive interval inherits the same discrepancy bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape
variable {ξ : ℝ} {r n : ℕ} {v : Triple}

structure Pattern (v : Triple) (r : ℕ) where
  list : Targets.Plan
  len : list.length = r
  large : 128 ≤ r
  small : ‖v‖ ≤ 1
  dense : ∀ i, r ≤ 16*list.count i
  disc : Targets.Discrepancy list v 14

theorem pattern_exists (g : Direction) (hc : g.c = 1/12) (h : |ξ| ≤ 1/8) (hr : 128 ≤ r) :
    Nonempty (Pattern (g.z + ξ • tilt) r) := by
  let v := g.z + ξ • tilt
  have s (i : Fin 3) : 1/8 ≤ v i ∧ v i ≤ 1 := by
    have ee : |ξ*tilt i| ≤ 1/8 := by
      have a : |tilt i| ≤ 1 := by fin_cases i <;> norm_num [tilt,Move.unit]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) a).trans h
    have hl : 3*(1/12) ≤ g.z i := by simpa only [hc] using g.lower i
    have hu := g.upper i
    change 1/8 ≤ _ + ξ*tilt i ∧ _ + ξ*tilt i ≤ 1
    constructor <;> linarith [abs_le.mp ee]
  have u : ∑ i, v i = 1 := by
    rw [Fin.sum_univ_three]
    change total v = _
    rw [total_add,total_smul,tilt_total,g.normalized]
    ring
  obtain ⟨l,hl,hh⟩ := Targets.greedy (fun i => (by linarith [s i] : 0 ≤ v i)) u r
  have b (k : ℕ) (hk : k ≤ l.length) :=
    Targets.lower u hk (l := l) (hh k (by omega))
  refine ⟨⟨l,hl,hr,?_,?_,fun k hk i => (b k hk i).trans (by norm_num)⟩⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [s i]
  intro i
  have t := b _ le_rfl i
  rw [List.take_length,hl] at t
  have a : (128:ℝ) ≤ r := by exact_mod_cast hr
  have e : (r:ℝ) ≤ 16*l.count i := by
    linarith only [a,abs_le.mp t,mul_le_mul_of_nonneg_left (s i).1 (Nat.cast_nonneg r)]
  exact_mod_cast e

namespace Pattern

variable (a : Pattern v r)

def stream : ℕ → List Move
  | 0 => []
  | n+1 => Targets.halving a.list ++ stream n

include a in
theorem pos : 0 < r := by have := a.large;omega
theorem long : 1 ≤ a.list.length := by rw [a.len];exact a.pos

theorem add (n m : ℕ) : a.stream (n+m) = a.stream n ++ a.stream m := by
  induction n with
  | zero => simp [stream]
  | succ n ih => rw [Nat.succ_add,stream,stream,ih,List.append_assoc]

theorem length (n : ℕ) : (a.stream n).length = n*r := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    rw [stream,List.length_append,ih,Targets.halving,Targets.moves_length,a.len,Nat.succ_mul,add_comm]

theorem duration (n : ℕ) : Move.duration (a.stream n) = n*log 2 := by
  induction n with
  | zero => simp [stream,Move.duration]
  | succ n ih =>
    rw [stream,Move.duration_append,Targets.duration_halving a.long,ih,Nat.cast_succ]
    ring

theorem budget (n : ℕ) : Move.Reliable v (a.stream n) (n*(2/(r:ℝ))) := by
  induction n with
  | zero =>
    intro t x
    simp [stream,Move.walk,Move.duration,Law.Budget,Law.expect]
  | succ n ih =>
    have h := Targets.reliable_halving a.small a.small a.long a.disc
    rw [a.len,sub_self,norm_zero,add_zero] at h
    rw [stream,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.append ih

def law (δ : ℝ) (n : ℕ) := Move.rounded δ (a.stream n)

theorem append (δ : ℝ) (n m : ℕ) (x : Position) (f : Position → ℝ) :
    (a.law δ (n+m) x).expect f = (a.law δ n x).expect (fun y => (a.law δ m y).expect f) := by
  rw [law,add, law,law]
  generalize a.stream n = as
  induction as generalizing x with
  | nil => rfl
  | cons b as ih => rw [List.cons_append,Move.rounded_step,Move.rounded_step,ih,ih]

end Pattern
end BorderRank.Tracking
