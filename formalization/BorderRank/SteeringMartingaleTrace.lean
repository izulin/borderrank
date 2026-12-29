import BorderRank.SteeringMartingaleSplit

/-!
# A discrete trace computation for the split process

At a reset opportunity let M increase by (reset - θ)(target - output),
using unit vectors. The conditional expectation of the quadratic form
on this increment is nearly twice the expected price gain, with an
error at most 6 max(p) τ². This identity does not require a stationary
output distribution, balanced targets or an asymptotic approximation
to the reset process.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real
open scoped Classical

structure Tracked where
  pos : Position
  M : Triple

namespace Move

def unit (j : Fin 3) : Triple := fun i => if j = i then 1 else 0

def direction (a : Move) (x : Position) : Triple := fun i => unit a.target i - unit x.out i

def mask (a : Move) (x : Position) : Triple := fun i => if active i a.target x.out then 1 else 0

def price (p : Triple) (a : Move) (x : Position) : ℝ := dot p (mask a x)

theorem trace_direction (p : Triple) (a : Move) (x : Position) :
    quad p (a.direction x) = 4*price p a x := by
  unfold price direction mask
  generalize a.target = j
  generalize x.out = k
  fin_cases j <;> fin_cases k <;>
    norm_num [dot,quad,unit,active,Fin.reduceAdd]

theorem price_bounds {p : Triple} {P : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (a : Move) (x : Position) : 0 ≤ price p a x ∧ price p a x ≤ P := by
  unfold price mask
  generalize a.target = j
  generalize x.out = k
  fin_cases j <;> fin_cases k <;>
    norm_num [dot,active,Fin.reduceAdd] <;>
    first | exact hp 0 | exact hp 1 | exact hp 2 | exact (hp 0).1.trans (hp 0).2

theorem dir_le (a : Move) (x : Position) (i : Fin 3) : |a.direction x i| ≤ 1 := by
  unfold direction unit
  split_ifs <;> norm_num

def track (a : Move) (x : Tracked) (r : Bool) : Tracked where
  pos := a.advance x.pos r
  M i := x.M i + ((if r then 1 else 0) - a.θ) * a.direction x.pos i

def trial (a : Move) (x : Tracked) : Law Tracked :=
  .split a.θ a.lo a.hi.le (.pure (a.track x false)) (.pure (a.track x true))

theorem mean_zero (a : Move) (x : Tracked) (i : Fin 3) :
    (a.trial x).expect (fun y => y.M i) = x.M i := by
  simp only [trial,Law.expect,track,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem trace_step (p : Triple) (a : Move) (x : Tracked) :
    (a.trial x).expect (fun y => quad p y.M) =
      quad p x.M + 4*a.θ*(1-a.θ)*price p a x.pos := by
  rw [show 4*a.θ*(1-a.θ)*price p a x.pos =
    a.θ*(1-a.θ)*quad p (a.direction x.pos) by rw [trace_direction]; ring]
  simp only [trial,Law.expect,track,Bool.false_eq_true,ite_false,ite_true,quad]
  ring

theorem gain_eq (a : Move) (x : Position) (r : Bool) (i : Fin 3) :
    (a.advance x r).gain i = x.gain i +
      (if r then a.time else 2*a.time) * mask a x i := by
  by_cases h : active i a.target x.out <;> simp [advance,mask,h]

theorem price_step (p : Triple) (a : Move) (x : Tracked) :
    (a.trial x).expect (fun y => dot p y.pos.gain) =
      dot p x.pos.gain + (2-a.θ)*a.time*price p a x.pos := by
  simp only [trial,Law.expect,track,dot,gain_eq,Bool.false_eq_true,ite_false,ite_true,price]
  ring

theorem time_error (a : Move) : a.time - a.θ ≤ a.time^2 := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp a.time) (exp_pos (-a.time)).le
  rw [← exp_add,add_neg_cancel,exp_zero,no_reset] at h
  linarith only [h,mul_le_mul_of_nonneg_left a.time_ge a.time_nonneg]

theorem trace_deficit (a : Move) :
    0 ≤ 2*(2-a.θ)*a.time - 4*a.θ*(1-a.θ) ∧
    2*(2-a.θ)*a.time - 4*a.θ*(1-a.θ) ≤ 6*a.time^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr (show a.θ ≤ 2 by linarith [a.hi]))
    (sub_nonneg.mpr a.time_ge)
  have h₂ := mul_nonneg a.lo (sub_nonneg.mpr a.time_ge)
  constructor
  · linarith only [h₁,sq_nonneg a.θ]
  · linarith only [a.time_error,h₂,pow_le_pow_left₀ a.lo a.time_ge 2]

def walk : List Move → Tracked → Law Tracked
  | [],x => .pure x
  | a::as,x => (a.trial x).bind (walk as)

theorem project (as : List Move) (x : Tracked) (f : Position → ℝ) :
    (walk as x).expect (fun y => f y.pos) = (run as x.pos).expect f := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    rw [walk,run,Law.expect_bind,Law.expect_bind]
    simp only [trial,step,Law.expect,ih]
    rfl

theorem mean_walk (as : List Move) (x : Tracked) (i : Fin 3) :
    (walk as x).expect (fun y => y.M i) = x.M i := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp only [walk,Law.expect_bind,ih,mean_zero]

def meshCost : List Move → ℝ
  | [] => 0
  | a::as => a.time^2 + meshCost as

def deficit (p : Triple) (x : Tracked) := 2*dot p x.pos.gain - quad p x.M

theorem deficit_step {p : Triple} {P : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (a : Move) (x : Tracked) :
    deficit p x ≤ (a.trial x).expect (deficit p) ∧
    (a.trial x).expect (deficit p) ≤ deficit p x + 6*P*a.time^2 := by
  unfold deficit
  rw [Law.expect_sub,Law.expect_mul,price_step,trace_step]
  obtain ⟨hl,hu⟩ := price_bounds hp a x.pos
  obtain ⟨h₁,h₂⟩ := a.trace_deficit
  constructor
  · linarith only [mul_nonneg h₁ hl]
  · linarith only [mul_le_mul h₂ hu hl (by positivity)]

theorem trace_walk {p : Triple} {P : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (as : List Move) (x : Tracked) :
    deficit p x ≤ (walk as x).expect (deficit p) ∧
    (walk as x).expect (deficit p) ≤ deficit p x + 6*P*meshCost as := by
  induction as generalizing x with
  | nil => simp [walk,Law.expect,meshCost]
  | cons a as ih =>
    rw [walk,Law.expect_bind,meshCost]
    obtain ⟨hl,hu⟩ := deficit_step hp a x
    constructor
    · exact hl.trans ((a.trial x).mono (fun y => (ih y).1))
    · apply le_trans ((a.trial x).mono (g := fun y => deficit p y + 6*P*meshCost as)
        (fun y => (ih y).2))
      rw [Law.expect_add,Law.expect_const]
      linarith only [hu]

theorem centered_variance (a : Move) (x : Tracked) (i : Fin 3) :
    (a.trial x).expect (fun y => (y.M i - x.M i)^2) ≤ a.time := by
  have h : (a.trial x).expect (fun y => (y.M i - x.M i)^2) =
      a.θ*(1-a.θ)*(a.direction x.pos i)^2 := by
    simp only [trial,Law.expect,track,Bool.false_eq_true,ite_false,ite_true]
    ring
  rw [h]
  have hd : (a.direction x.pos i)^2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (a.dir_le x.pos i) 2
  have hh := mul_nonneg a.lo (sub_nonneg.mpr a.hi.le)
  apply (mul_le_of_le_one_right hh hd).trans
  linarith [a.time_ge,sq_nonneg a.θ]

theorem second_step (a : Move) (x : Tracked) (i : Fin 3) :
    (a.trial x).expect (fun y => y.M i ^ 2) ≤ (x.M i)^2 + a.time := by
  have h := (a.trial x).expect_sq_add (x.M i) (fun y => y.M i - x.M i)
  simp only [add_sub_cancel,Law.expect_sub,mean_zero,Law.expect_const,sub_self,
    mul_zero,add_zero] at h
  exact h.le.trans (add_le_add le_rfl (centered_variance a x i))

theorem fourth_shift {u v : ℝ} (h : |v-u| ≤ 1) :
    v^4 ≤ u^4 + 4*u^3*(v-u) + (8*u^2+3)*(v-u)^2 := by
  have h₂ : (v-u)^2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have he : 0 ≤ 2*(u-(v-u))^2 + 3*(1-(v-u)^2) := by nlinarith
  linarith only [mul_nonneg he (sq_nonneg (v-u))]

theorem fourth_step (a : Move) (x : Tracked) (i : Fin 3) :
    (a.trial x).expect (fun y => y.M i ^ 4) ≤ (x.M i)^4 + (8*(x.M i)^2+3)*a.time := by
  have he (r : Bool) : |(a.track x r).M i - x.M i| ≤ 1 := by
    simp only [track,add_sub_cancel_left,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (a.dir_le x.pos i) (abs_nonneg _))
    rw [mul_one]
    rw [abs_le]
    split <;> constructor <;> linarith [a.hi,a.lo]
  let f := fun y : Tracked => (x.M i)^4 + 4*(x.M i)^3*(y.M i-x.M i)
    + (8*(x.M i)^2+3)*(y.M i-x.M i)^2
  have h : (a.trial x).expect (fun y => y.M i ^ 4) ≤ (a.trial x).expect f :=
    add_le_add (mul_le_mul_of_nonneg_left (fourth_shift (he false)) (sub_nonneg.mpr a.hi.le))
      (mul_le_mul_of_nonneg_left (fourth_shift (he true)) a.lo)
  unfold f at h
  simp only [Law.expect_add,Law.expect_const,Law.expect_mul,Law.expect_sub,mean_zero,
    sub_self,mul_zero,add_zero] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (centered_variance a x i)
    (by positivity)))

theorem moment_walk (as : List Move) (x : Tracked) (i : Fin 3) :
    (walk as x).expect (fun y => y.M i ^ 2) ≤ (x.M i)^2 + duration as ∧
    (walk as x).expect (fun y => y.M i ^ 4) ≤
      (x.M i)^4 + (8*(x.M i)^2+3)*duration as + 4*(duration as)^2 := by
  induction as generalizing x with
  | nil => simp [walk,Law.expect,duration]
  | cons a as ih =>
    rw [walk,duration,Law.expect_bind,Law.expect_bind]
    constructor
    · apply le_trans ((a.trial x).mono
        (g := fun y => (y.M i)^2 + duration as) (fun y => (ih y).1))
      rw [Law.expect_add,Law.expect_const]
      linarith only [second_step a x i]
    · apply le_trans ((a.trial x).mono
        (g := fun y => (y.M i)^4 + (8*(y.M i)^2+3)*duration as + 4*(duration as)^2)
        (fun y => (ih y).2))
      simp only [mul_comm (8*_^2+3) (duration as),Law.expect_add,Law.expect_mul,Law.expect_const]
      linarith only [fourth_step a x i,
        mul_le_mul_of_nonneg_left (second_step a x i) (duration_nonneg as),sq_nonneg a.time]

end Move
end BorderRank.Steering
