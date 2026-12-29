import BorderRank.TrackingInduction
import BorderRank.TrackingRollout
import BorderRank.SteeringStates

/-! Auxiliary dimensions and prices through all runs. The height and
the logarithmic reserve decrease at every elementary move. Restarting
changes only the length of the reader interval and the polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical

structure Tape (A : Arena) (D : ℕ) : Prop where
  large : 128 ≤ D
  span : A.L ≤ D
  rate : A.r = D^4
  grid : A.δ = 1/(D:ℝ)^13

def height (D m : ℕ) := D^100-4*D^30*m
def readers (D : ℕ) := 4*D^30
def channel (D u m : ℕ) := readers D * height D u + 2*D^30*(m-u)
def reserve (D : ℕ) := D^240
def logReserve (D m : ℕ) := log (reserve D) + 4 - m*debit D
def lossRatio : ℝ := 1/10^12
def credit (A : Arena) (D : ℕ) (G : ℝ) (d m : ℕ) :=
  G * lossRatio^d * exp (-((A.L:ℝ)*A.r - m)*debit D)
def fee (D : ℕ) (G : ℝ) := 2*(D:ℝ)^60*G

def state (A : Arena) (D : ℕ) (G : ℝ) (d u m : ℕ) (v : Sizes) (x : Position) (r : ℝ) : Node :=
  ⟨v,x,logReserve D m,height D m,channel D u m,credit A D G d m * r⟩

namespace Tape
variable {A : Arena} {D u m d : ℕ} {G : ℝ}
    (p : Tape A D)
include p

theorem ten : 10 ≤ D := by have := p.large;omega
theorem pos : 0 < D := by have := p.large;omega
theorem step_bound : A.L*A.r ≤ D^5 := by
  rw [p.rate,show D^5=D*D^4 by ring]
  exact Nat.mul_le_mul_right _ p.span

theorem height_bound (hm : m ≤ A.L*A.r) :
    D^100 ≤ 2*height D m ∧ 10*D^30 ≤ height D m ∧
    4 ≤ height D m ∧ (D^30)^2 ≤ height D m := by
  have h₁ := Nat.mul_le_mul_left (4*D^30) (hm.trans p.step_bound)
  have h₂ : 10*D^60 ≤ D^100 := by
    rw [show D^100=D^40*D^60 by ring]
    exact Nat.mul_le_mul_right _ (p.ten.trans (Nat.le_self_pow (by decide) D))
  have h₃ : 10*D^30 ≤ D^60 := by
    rw [show D^60 = D*D^30*D^29 by ring]
    apply le_trans (Nat.mul_le_mul_right _ p.ten)
    exact Nat.le_mul_of_pos_right _ (pow_pos p.pos _)
  have h₄ : 4*D^30*D^5 ≤ 4*D^60 := by
    rw [Nat.mul_assoc,← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.pos (by decide))
  have h₅ := p.ten.trans (Nat.le_self_pow (by decide : 60 ≠ 0) D)
  rw [← Nat.pow_mul,show 30*2=60 by rfl]
  unfold height
  omega

theorem channel_bound (hu : u ≤ m) (hm : m ≤ A.L*A.r) :
    readers D * height D m ≤ channel D u m ∧
    D^30*(height D m+(D^30)^2) ≤ channel D u m := by
  have h : height D m ≤ height D u :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hu) _
  have e := Nat.mul_le_mul_left (readers D) h
  unfold channel
  constructor
  · omega
  apply le_trans _ (e.trans (Nat.le_add_right ..))
  unfold readers
  rw [Nat.mul_assoc 4,← Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := (p.height_bound hm).2.2.2;omega)

theorem debit_le : (A.L:ℝ)*A.r*debit D ≤ 1 := by
  have hp := p.pos
  have d : (128:ℝ) ≤ D := by exact_mod_cast p.large
  have l : (A.L:ℝ)*A.r ≤ (D:ℝ)^5 := by exact_mod_cast p.step_bound
  rw [debit,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,
    show (D:ℝ)^24=(D:ℝ)^5*D^19 by ring]
  have h := le_self_pow₀ (by linarith : (1:ℝ) ≤ D) (by decide : 19 ≠ 0)
  exact mul_le_mul l (by linarith) (by norm_num) (by positivity)

theorem wire_big (hm : m ≤ A.L*A.r) {x : Position} {i : Fin 3} (hx : 0 ≤ x.gain i) :
    2*(reserve D:ℝ)*exp (x.gain i) ≤ actual (logReserve D m) x i := by
  let R := reserve D
  have hp : 0 < R := pow_pos p.pos _
  have hl : (1:ℝ) ≤ R := by exact_mod_cast hp
  have hh : 1 ≤ exp (x.gain i) := one_le_exp_iff.mpr hx
  have he : (m:ℝ)*debit D ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ) ≤ (A.L:ℝ)*A.r)
      (debit_bounds p.ten).1).trans p.debit_le
  have a : exp (log R + x.gain i + 3) ≤ exp (logReserve D m+x.gain i) :=
    exp_le_exp.mpr (by unfold logReserve R;linarith)
  rw [exp_add,exp_add,exp_log (by positivity : (0:ℝ)<R)] at a
  have b := Nat.lt_floor_add_one (exp (logReserve D m+x.gain i))
  have c := one_le_mul_of_one_le_of_one_le hl hh
  have d := mul_le_mul_of_nonneg_left (add_one_le_exp 3) (zero_le_one.trans c)
  unfold actual
  change 2*(R:ℝ)*_ ≤ _
  linarith only [a,b,c,d]

theorem wire (hm : m ≤ A.L*A.r) {x : Position} {i : Fin 3} (hx : 0 ≤ x.gain i) :
    (reserve D:ℝ)*exp (x.gain i) ≤ actual (logReserve D m) x i := by
  linarith only [p.wire_big hm hx,
    show 0 ≤ (reserve D:ℝ)*exp (x.gain i) by positivity]

theorem wire_bound (hm : m ≤ A.L*A.r) {x : Position} {i : Fin 3} (hx : 0 ≤ x.gain i) :
    D^110 ≤ actual (logReserve D m) x i ∧
    (height D m)^2 ≤ actual (logReserve D m) x i := by
  have le : reserve D ≤ actual (logReserve D m) x i := Nat.cast_le (α:=ℝ) |>.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp_iff.mpr hx)).trans (p.wire hm hx))
  refine ⟨(Nat.pow_le_pow_right p.pos (by decide : 110 ≤ 240)).trans le,?_⟩
  have hh := Nat.pow_le_pow_left (show height D m ≤ D^100 from Nat.sub_le ..) 2
  rw [← Nat.pow_mul] at hh
  exact hh.trans ((Nat.pow_le_pow_right p.pos (by decide : 100*2 ≤ 240)).trans le)

theorem credit_bound (hm : m ≤ A.L*A.r) (hg : 0 ≤ G) (d : ℕ) :
    0 ≤ credit A D G d m ∧ credit A D G d m ≤ G := by
  have h : (m:ℝ) ≤ (A.L:ℝ)*A.r := by exact_mod_cast hm
  have e : exp (-((A.L:ℝ)*A.r - m)*debit D) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (debit_bounds p.ten).1)
  have pp : 0 ≤ lossRatio := by norm_num [lossRatio]
  unfold credit
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) e).trans
    (mul_le_of_le_one_right hg (pow_le_one₀ pp (by norm_num [lossRatio])))⟩

theorem fee_le (hg : 0 ≤ G) : G ≤ fee D G := by
  apply le_mul_of_one_le_left hg
  have h : 1 ≤ (D:ℝ) := by exact_mod_cast p.pos
  linarith [one_le_pow₀ h (n:=60)]

end Tape
end BorderRank.Tracking
