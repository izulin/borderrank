import BorderRank.Tripod
import Mathlib.Tactic.FinCases

/-!
# Appendix B. A discrete proof of the occupation estimate

For the copy-index argument the starting wires may have arbitrarily
large denominators. This permits using unit decrements throughout. We
compare each gain to twice its reset probability on the two private
legs. A telescoping correction for the current output turns each
coordinate into a martingale. The correction vanishes in the price.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace BorderRank.Tripod.Walk
open Real

/-- A finite average, with only the properties needed below. -/
structure Law (α : Type) where
  avg : (α → ℝ) → ℝ
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → avg f ≤ avg g
  add : ∀ f g, avg (fun a => f a + g a) = avg f + avg g
  scale : ∀ (c : ℝ) f, avg (fun a => c*f a) = c * avg f
  const : ∀ (c : ℝ), avg (fun _ => c) = c

namespace Law
variable {α β : Type}

def single (a : α) : Law α where
  avg f := f a
  mono h := h a
  add _ _ := rfl
  scale _ _ := rfl
  const _ := rfl

def mix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Law α) : Law α where
  avg f := (1-t)*x.avg f + t*y.avg f
  mono h := add_le_add (mul_le_mul_of_nonneg_left (x.mono h) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (y.mono h) ht)
  add f g := by rw [x.add,y.add]; ring
  scale c f := by rw [x.scale,y.scale]; ring
  const c := by rw [x.const,y.const]; ring

def bind (d : Law α) (k : α → Law β) : Law β where
  avg f := d.avg fun a => (k a).avg f
  mono h := d.mono fun a => (k a).mono h
  add f g := by simp_rw [fun a => (k a).add f g, d.add]
  scale c f := by simp_rw [fun a => (k a).scale c f, d.scale]
  const c := by simp_rw [fun a => (k a).const c, d.const]

def map (d : Law α) (f : α → β) : Law β := d.bind fun a => single (f a)

theorem div (d : Law α) (f : α → ℝ) (c : ℝ) :
    d.avg (fun a => f a / c) = d.avg f / c := by
  simp only [div_eq_inv_mul,d.scale]

theorem square (d : Law α) (x y : α → ℝ) (m L : ℝ) (eq : ∀ a, x a = m + y a)
    (zero : d.avg y = 0) (var : d.avg (fun a => (y a)^2) ≤ L) :
    d.avg (fun a => (x a)^2) ≤ m^2 + L := by
  have e : (fun a => (x a)^2) = fun a => (m^2 + 2*m*y a) + (y a)^2 := by
    funext a
    rw [eq]
    ring
  rw [e,d.add,d.add,d.const,d.scale,zero]
  linarith

end Law

abbrev Leg := Fin 3

def rho (h : Arms) (i : Leg) := if i=0 then h.t else if i=1 then h.u else h.v
def weight (h : Arms) (i : Leg) := if i=0 then h.X else if i=1 then h.Y else h.Z
def price (h : Arms) (d : Leg → ℝ) := h.X*d 0 + h.Y*d 1 + h.Z*d 2
def z (h : Arms) (i : Leg) := (1-rho h i)/2
def indicator (k i : Leg) : ℝ := if k=i then 1 else 0
def hit (o j i : Leg) : ℝ := if o ≠ j ∧ (o = i ∨ j = i) then 1 else 0
def bit (b : Bool) : ℝ := if b then 1 else 0

variable (h : Arms)

theorem rho_pos (i : Leg) : 0 < rho h i := by
  unfold rho
  split_ifs <;> first | exact h.tpos | exact h.upos | exact h.vpos

theorem rho_lt (i : Leg) : rho h i < 1 := by
  unfold rho
  split_ifs <;> first | exact h.tlt | exact h.ult | exact h.vlt

theorem z_pos (i : Leg) : 0 < z h i := div_pos (sub_pos.mpr (rho_lt h i)) (by norm_num)

theorem z_sum : z h 0 + z h 1 + z h 2 = 1 := by
  norm_num [z,rho]
  linarith [h.sum]

def targets : Law Leg where
  avg f := z h 0 * f 0 + z h 1 * f 1 + z h 2 * f 2
  mono hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hh 0) (z_pos h 0).le)
    (mul_le_mul_of_nonneg_left (hh 1) (z_pos h 1).le))
    (mul_le_mul_of_nonneg_left (hh 2) (z_pos h 2).le)
  add _ _ := by ring
  scale _ _ := by ring
  const c := by linear_combination c * z_sum h

theorem targets_indicator (i : Leg) :
    (targets h).avg (fun j => indicator j i) = z h i := by
  fin_cases i <;> norm_num [targets,indicator]

theorem targets_hit (o i : Leg) :
    (targets h).avg (fun j => hit o j i) = z h i + rho h i * indicator o i := by
  by_cases a : o = i
  · subst o
    have eq : (fun j => hit i j i) = fun j => 1 + (-1)*indicator j i := by
      funext j
      by_cases hh : i=j
      · subst j; simp [hit,indicator]
      · simp [hit,indicator,hh,Ne.symm hh]
    rw [eq,Law.add,Law.const,Law.scale,targets_indicator]
    simp only [indicator,ite_true,z]
    ring
  · have eq : (fun j => hit o j i) = fun j => indicator j i := by
      funext j
      by_cases hh : j=i
      · subst j; simp [hit,indicator,a]
      · simp [hit,indicator,hh,a]
    rw [eq,targets_indicator]
    simp [indicator,a]

theorem price_hit (o : Leg) :
    (targets h).avg (fun j => price h (hit o j)) = 1/2 := by
  unfold price
  rw [Law.add,Law.add,Law.scale,Law.scale,Law.scale,
    targets_hit,targets_hit,targets_hit]
  fin_cases o <;> norm_num [indicator,z,rho] <;>
    linarith only [h.tX,h.uY,h.vZ,h.length]

def theta (n : ℕ) : ℝ := 1/((n:ℝ)+3)
def tau (n : ℕ) : ℝ := log (((n:ℝ)+3)/(n+2))

theorem theta_pos (n : ℕ) : 0 < theta n := by unfold theta; positivity

theorem theta_le (n : ℕ) : theta n ≤ 1/2 := by
  unfold theta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem theta_one (n : ℕ) : theta n ≤ 1 := by linarith [theta_le n]

theorem theta_tau (n : ℕ) : theta n ≤ tau n := by
  have low := Real.log_le_sub_one_of_pos
    (show 0 < ((n:ℝ)+2)/(n+3) by positivity)
  rw [log_div (by positivity) (by positivity)] at low
  unfold tau theta
  rw [log_div (by positivity) (by positivity)]
  have eq : ((n:ℝ)+2)/(n+3) = 1-1/((n:ℝ)+3) := by field_simp; ring
  linarith

theorem tau_le (n : ℕ) : tau n ≤ theta n + 2*(theta n)^2 := by
  have up := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+3)/(n+2) by positivity)
  unfold tau theta
  refine up.trans ?_
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

def flips (n : ℕ) : Law Bool :=
  Law.mix (theta n) (theta_pos n).le (theta_one n) (Law.single false) (Law.single true)

abbrev Choice := Leg × Bool

def lottery (n : ℕ) : Law Choice :=
  (targets h).bind fun j => (flips n).map fun b => (j,b)

def move (o : Leg) (c : Choice) : Leg := if c.2 then c.1 else o

theorem lottery_avg (n : ℕ) (f : Choice → ℝ) :
    (lottery h n).avg f = (targets h).avg (fun j =>
      (1-theta n) * f (j,false) + theta n * f (j,true)) := rfl

theorem lottery_fst (n : ℕ) (f : Leg → ℝ) :
    (lottery h n).avg (fun c => f c.1) = (targets h).avg f := by
  rw [lottery_avg]
  congr 1
  funext j
  dsimp
  ring

theorem lottery_bit (n : ℕ) : (lottery h n).avg (fun c => bit c.2) = theta n := by
  rw [lottery_avg]
  simp [bit,Law.const]

def inc (n : ℕ) (o i : Leg) (c : Choice) :=
  (2 * theta n * hit o c.1 i - (1-(rho h i)^2)*theta n) +
    2 * rho h i * (indicator (move o c) i - indicator o i)

def incPrice (n : ℕ) (o : Leg) (c : Choice) :=
  2 * theta n * price h (hit o c.1) - theta n

theorem inc_mean (n : ℕ) (o i : Leg) : (lottery h n).avg (inc h n o i) = 0 := by
  have eq : inc h n o i = fun c =>
      (2 * theta n * hit o c.1 i + (-(1-(rho h i)^2)*theta n)) +
        2 * rho h i * (indicator (move o c) i + (-indicator o i)) := by
    funext
    unfold inc
    ring
  have m : (lottery h n).avg (fun c => indicator (move o c) i) =
      (1-theta n) * indicator o i + theta n * z h i := by
    rw [lottery_avg]
    simp only [move, Bool.false_eq_true, ite_false, ite_true]
    rw [Law.add,Law.const,Law.scale,targets_indicator]
  rw [eq,Law.add,Law.add,Law.scale,Law.const, Law.scale, Law.add, Law.const,m,
    lottery_fst h n (fun j => hit o j i), targets_hit]
  unfold z
  ring

theorem incPrice_mean (n : ℕ) (o : Leg) : (lottery h n).avg (incPrice h n o) = 0 := by
  unfold incPrice
  simp only [sub_eq_add_neg]
  rw [Law.add,Law.const,Law.scale,lottery_fst h n (fun j => price h (hit o j)),price_hit]
  ring

theorem price_interval (o j : Leg) : 0 ≤ price h (hit o j) ∧ price h (hit o j) ≤ 9/8 := by
  have e (i : Leg) : 0 ≤ hit o j i ∧ hit o j i ≤ 1 := by unfold hit; split <;> norm_num
  have f (i : Leg) (w : ℝ) (hw : 0 < w) : 0 ≤ w * hit o j i ∧ w * hit o j i ≤ w :=
    ⟨mul_nonneg hw.le (e i).1, mul_le_of_le_one_right hw.le (e i).2⟩
  have X := f 0 _ h.Xpos
  have Y := f 1 _ h.Ypos
  have Z := f 2 _ h.Zpos
  unfold price
  constructor <;> linarith [h.length_le]

theorem incPrice_var (n : ℕ) (o : Leg) :
    (lottery h n).avg (fun c => incPrice h n o c ^ 2) ≤ 4 * theta n ^ 2 := by
  refine le_trans ((lottery h n).mono (g:=fun _ => 4*theta n ^ 2) ?_) (Law.const ..).le
  intro c
  obtain ⟨lo,hi⟩ := price_interval h o c.1
  have ht := theta_pos n
  have hh : |incPrice h n o c| ≤ |2*theta n| := by
    rw [abs_of_pos (show 0 < 2*theta n by positivity),abs_le]
    unfold incPrice
    constructor <;> nlinarith
  linarith [sq_le_sq.mpr hh]

theorem inc_var (n : ℕ) (o i : Leg) :
    (lottery h n).avg (fun c => inc h n o i c ^ 2) ≤
      8 * theta n ^ 2 + 8 * rho h i ^ 2 * theta n := by
  refine le_trans ((lottery h n).mono
    (g:=fun c => 8 * theta n ^ 2 + 8 * rho h i ^ 2 * bit c.2) ?_) ?_
  · intro c
    let a := 2 * theta n * hit o c.1 i - (1-(rho h i)^2)*theta n
    let d := 2 * rho h i * (indicator (move o c) i - indicator o i)
    have ht := theta_pos n
    have hi : 0 ≤ 1-(rho h i)^2 := by nlinarith [rho_pos h i,rho_lt h i]
    have aa : a^2 ≤ (2*theta n)^2 := by
      rw [sq_le_sq,abs_of_pos (show 0 < 2*theta n by positivity),abs_le]
      unfold a hit
      split <;> constructor <;>
        nlinarith [mul_nonneg (sq_nonneg (rho h i)) ht.le]
    have dd : d^2 ≤ 4 * rho h i ^ 2 * bit c.2 := by
      unfold d move indicator bit
      split_ifs <;> nlinarith [sq_nonneg (rho h i)]
    change (a+d)^2 ≤ _
    nlinarith only [aa,dd,sq_nonneg (a-d)]
  · rw [Law.add,Law.const,Law.scale,lottery_bit]

/-- Cumulative gains on the legs and the auxiliary variables for the proof. -/
structure State where
  o : Leg
  d : Leg → ℝ
  proxy : Leg → ℝ
  time : ℝ
  resets : ℝ
  energy : ℝ

def start : State := ⟨0,fun _ => 0,fun _ => 0,0,0,0⟩

def step (n : ℕ) (s : State) (c : Choice) : State :=
  ⟨move s.o c,
   fun i => s.d i + (2-bit c.2)*tau n*hit s.o c.1 i,
   fun i => s.proxy i + 2 * theta n * hit s.o c.1 i,
   s.time + theta n,
   s.resets + theta n * bit c.2,
   s.energy + theta n ^ 2⟩

def M (i : Leg) (s : State) := s.proxy i - (1 - rho h i ^ 2) * s.time +
  2 * rho h i * (indicator s.o i - indicator 0 i)

def P (s : State) := price h s.proxy - s.time

theorem step_M (s : State) (n : ℕ) (i : Leg) (c : Choice) :
    M h i (step n s c) = M h i s + inc h n s.o i c := by
  unfold M step inc
  dsimp only
  ring

theorem step_P (s : State) (n : ℕ) (c : Choice) :
    P h (step n s c) = P h s + incPrice h n s.o c := by
  unfold P step price incPrice
  dsimp only [price]
  ring

def process : ℕ → State → Law State
  | 0,s => Law.single s
  | n+1,s => (lottery h n).bind fun c => process n (step n s c)

theorem process_avg (n : ℕ) (s : State) (f : State → ℝ) :
    (process h (n+1) s).avg f =
      (lottery h n).avg (fun c => (process h n (step n s c)).avg f) := by rw [process]; rfl

def time : ℕ → ℝ
  | 0 => 0
  | n+1 => theta n + time n

def energy : ℕ → ℝ
  | 0 => 0
  | n+1 => theta n ^ 2 + energy n

theorem time_le (n : ℕ) : time n ≤ log ((n:ℝ)+2) := by
  induction n with
  | zero => norm_num [time, Real.log_nonneg]
  | succ n ih =>
    rw [time,Nat.cast_succ,show (n:ℝ)+1+2=n+3 by ring]
    have hh := theta_tau n
    rw [tau,log_div (by positivity) (by positivity)] at hh
    linarith

theorem log_le (n : ℕ) : log ((n:ℝ)+2) ≤ time n + 2*energy n + 1 := by
  induction n with
  | zero =>
    norm_num [time,energy]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  | succ n ih =>
    rw [time,energy,Nat.cast_succ,show (n:ℝ)+1+2=n+3 by ring]
    have hh := tau_le n
    rw [tau,log_div (by positivity) (by positivity)] at hh
    linarith

theorem energy_le (n : ℕ) : energy n ≤ 1 := by
  suffices energy n ≤ 1 - 1/((n:ℝ)+2) from by linarith [show 0 < 1/((n:ℝ)+2) by positivity]
  induction n with
  | zero => norm_num [energy]
  | succ n ih =>
    rw [energy,Nat.cast_succ,show (n:ℝ)+1+2=n+3 by ring]
    have hh : theta n ^ 2 ≤ 1/((n:ℝ)+2) - 1/(n+3) := by
      unfold theta
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith

theorem P_estimate (n : ℕ) (s : State) :
    (process h n s).avg (fun t => P h t ^ 2) ≤ P h s ^ 2 + 4 * energy n := by
  induction n generalizing s with
  | zero => simp [process,Law.single,energy]
  | succ n ih =>
    rw [process_avg,energy]
    refine le_trans ((lottery h n).mono (fun c => ih (step n s c))) ?_
    rw [Law.add,Law.const]
    have v := (lottery h n).square (fun c => P h (step n s c)) _ (P h s) _
      (step_P h s n) (incPrice_mean h n s.o) (incPrice_var h n s.o)
    linarith only [v]

theorem M_estimate (n : ℕ) (s : State) (i : Leg) :
    (process h n s).avg (fun t => M h i t ^ 2) ≤
      M h i s ^ 2 + 8 * energy n + 8 * rho h i ^ 2 * time n := by
  induction n generalizing s with
  | zero => simp [process,Law.single,energy,time]
  | succ n ih =>
    rw [process_avg,energy,time]
    refine le_trans ((lottery h n).mono (fun c => ih (step n s c))) ?_
    rw [Law.add,Law.add,Law.const,Law.const]
    have v := (lottery h n).square (fun c => M h i (step n s c)) _ (M h i s) _
      (step_M h s n i) (inc_mean h n s.o i) (inc_var h n s.o i)
    linarith only [v]

theorem resets_estimate (n : ℕ) (s : State) :
    (process h n s).avg State.resets ≤ s.resets + energy n := by
  induction n generalizing s with
  | zero => simp [process,Law.single,energy]
  | succ n ih =>
    rw [process_avg,energy]
    refine le_trans ((lottery h n).mono (fun c => ih (step n s c))) ?_
    dsimp only [step]
    rw [Law.add,Law.add,Law.const,Law.const,Law.scale,lottery_bit]
    linarith

end BorderRank.Tripod.Walk
