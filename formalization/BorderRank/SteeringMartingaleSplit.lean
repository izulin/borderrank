import BorderRank.SteeringMartingale

/-!
# The polynomial split transition

The ordinary branch keeps the output and adds two time units per unit
elapsed. Exchange resets to the target and adds one. When output and
target coincide the two subtrees are identical. The finite construction
therefore needs neither a continuous clock nor a Poisson coupling.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

open Real
open scoped Classical

structure Position where
  out : Fin 3
  gain : Triple

structure Move where
  target : Fin 3
  θ : ℝ
  lo : 0 ≤ θ
  hi : θ < 1

namespace Move

def time (a : Move) : ℝ := -log (1-a.θ)

theorem time_nonneg (a : Move) : 0 ≤ a.time :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr a.hi.le) (sub_le_self _ a.lo))

theorem time_ge (a : Move) : a.θ ≤ a.time := by
  unfold time
  linarith [log_le_sub_one_of_pos (sub_pos.mpr a.hi)]

theorem no_reset (a : Move) : exp (-a.time) = 1-a.θ := by
  rw [time,neg_neg,exp_log (sub_pos.mpr a.hi)]

def active (i j k : Fin 3) : Prop :=
  (j = i+1 ∧ k = i+2) ∨ (j = i+2 ∧ k = i+1)

def advance (a : Move) (x : Position) (reset : Bool) : Position where
  out := if reset then a.target else x.out
  gain i := x.gain i + if active i a.target x.out then
    if reset then a.time else 2*a.time else 0

def step (a : Move) (x : Position) : Law Position :=
  .split a.θ a.lo a.hi.le (.pure (a.advance x false)) (.pure (a.advance x true))

theorem same_output (a : Move) (x : Position) (h : a.target = x.out)
    (f : Position → ℝ) : (a.step x).expect f = f x := by
  have heq (r : Bool) : a.advance x r = x := by
    have hna (i : Fin 3) : ¬active i x.out x.out := by
      have h' : ∀ i j : Fin 3, ¬active i j j := by
        intro i j
        unfold active
        fin_cases i <;> fin_cases j <;> decide
      exact h' i x.out
    simp only [advance,h,hna,ite_self,ite_false,add_zero]
  simp only [step,Law.expect,heq]
  ring

theorem gain_mono (a : Move) (x : Position) (r : Bool) (i : Fin 3) :
    x.gain i ≤ (a.advance x r).gain i := by
  simp only [advance,le_add_iff_nonneg_right]
  split
  · split <;> linarith [a.time_nonneg]
  · exact le_rfl

theorem gain_expect (a : Move) (x : Position) (i : Fin 3) :
    (a.step x).expect (fun y => y.gain i - x.gain i) =
      if active i a.target x.out then (2-a.θ)*a.time else 0 := by
  simp only [step,Law.expect,advance]
  split <;> simp
  ring

theorem out_expect (a : Move) (x : Position) (f : Fin 3 → ℝ) :
    (a.step x).expect (fun y => f y.out) = (1-a.θ)*f x.out + a.θ*f a.target := rfl

def run : List Move → Position → Law Position
  | [],x => .pure x
  | a::as,x => (a.step x).bind (run as)

def duration : List Move → ℝ
  | [] => 0
  | a::as => a.time + duration as

theorem duration_nonneg (as : List Move) : 0 ≤ duration as := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact add_nonneg a.time_nonneg ih

theorem duration_append (as bs : List Move) :
    duration (as ++ bs) = duration as + duration bs := by
  induction as <;> simp [duration, *,add_assoc]

theorem run_append (as bs : List Move) (x : Position) (f : Position → ℝ) :
    (run (as ++ bs) x).expect f =
      (run as x).expect (fun y => (run bs y).expect f) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,run,Law.expect_bind,ih]

/-- Loss of memory after the first reset is exact for every target list. -/
theorem out_affine (as : List Move) (f : Fin 3 → ℝ) :
    ∃ c : ℝ, ∀ x : Position,
      (run as x).expect (fun y => f y.out) = exp (-duration as) * f x.out + c := by
  induction as with
  | nil => exact ⟨0,fun x => by simp [run,Law.expect,duration]⟩
  | cons a as ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨exp (-duration as)*a.θ*f a.target + c,fun x => ?_⟩
    simp only [run,Law.expect_bind,hc,Law.expect_add,Law.expect_mul,Law.expect_const,
      out_expect,duration,neg_add,exp_add,no_reset]
    ring

/-- The covariance formula from Appendix B at arbitrary move boundaries. -/
theorem out_covariance (μ : Law Position) (as : List Move) (f g : Fin 3 → ℝ) :
    μ.expect (fun x => (f x.out - μ.expect (fun z => f z.out)) *
      (run as x).expect (fun y => g y.out)) =
      exp (-duration as) * (μ.expect (fun x => f x.out * g x.out) -
        μ.expect (fun x => f x.out) * μ.expect (fun x => g x.out)) := by
  obtain ⟨c,hc⟩ := out_affine as g
  let m := μ.expect (fun x => f x.out)
  rw [show (fun x : Position => (f x.out - m) * (run as x).expect (fun y => g y.out)) =
      (fun x => exp (-duration as) * (f x.out * g x.out) -
        (exp (-duration as)*m)*g x.out + c*f x.out - c*m) from
    funext fun x => by rw [hc]; ring]
  rw [Law.expect_sub,Law.expect_add,Law.expect_sub,Law.expect_mul,Law.expect_mul,
    Law.expect_mul,Law.expect_const]
  unfold m
  ring

end Move
end BorderRank.Steering
