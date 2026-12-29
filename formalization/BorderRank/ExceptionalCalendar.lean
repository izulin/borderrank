import BorderRank.ExceptionalDrift

/-! # Time shifts and the active list at each phase -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k i j n : ℕ} {s t : ℝ}

theorem smooth_pos (k : ℕ) : 0 < smooth k := pow_pos (poly_pos _) _
theorem smooth_one (k : ℕ) : 1 ≤ smooth k := one_le_pow₀ (poly_ge _)
theorem floor_pos (k : ℕ) : 0 < floor k := exp_pos _
theorem dust_pos (k : ℕ) : 0 < dust k := exp_pos _
theorem floor_small (k : ℕ) : floor k ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (poly_pos _).le))

theorem factor (f : Large k) : 4*span k ≤ smooth k :=
  (mul_le_mul_of_nonneg_left f.span_high (by norm_num)).trans
    (pmul f.big (by norm_num) (by decide))

theorem smudge (f : Large k) : 0 < smooth k-span k := by
  linarith only [factor f,span_pos k]

theorem log_main (k : ℕ) : log (M k) ≤ poly k := by
  rw [M,log_pow,poly]
  linarith only [mul_le_mul_of_nonneg_left Clock.logtwo.2 (Nat.cast_nonneg (α:=ℝ) k)]

theorem exp_main (k : ℕ) : M k ≤ exp (poly k) :=
  (log_le_iff_le_exp (M_pos k)).mp (log_main _)

theorem exp_scale (k : ℕ) (n : ℕ) : M k^n ≤ exp ((n:ℝ)*poly k) :=
  (pow_le_pow_left₀ (M_pos _).le (exp_main k) _).trans_eq (exp_nat_mul ..).symm

theorem trash (_f : Large k) : M k^10*dust k ≤ exp (-(90*poly k)) := by
  apply (mul_le_mul_of_nonneg_right (exp_scale k _) (dust_pos k).le).trans
  rw [dust,← exp_add,Nat.cast_ofNat]
  exact le_of_eq (by congr 1;ring)

def tick (k i : ℕ) := (i:ℝ)*span k
def delay (k i j : ℕ) := smooth k + (tick k j - tick k i)

theorem tick_pos (k i : ℕ) : 0 ≤ tick k i := mul_nonneg (by positivity) (span_pos k).le
theorem tick_mono (h : i ≤ j) (k : ℕ) : tick k i ≤ tick k j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (span_pos _).le
@[simp] theorem tick_zero (k : ℕ) : tick k 0 = 0 := by simp [tick]
@[simp] theorem tick_succ (k i : ℕ) : tick k (i+1) = tick k i + span k := by
  rw [tick,tick,Nat.cast_succ,add_mul,one_mul]
@[simp] theorem delay_self (k i : ℕ) : delay k i i = smooth k := by simp [delay]
theorem delay_le (h : i ≤ j) (k : ℕ) : smooth k ≤ delay k i j :=
  le_add_of_nonneg_right (sub_nonneg.mpr (tick_mono h k))
theorem delay_pos (h : i ≤ j) (k : ℕ) : 0 < delay k i j :=
  (smooth_pos k).trans_le (delay_le h k)
theorem delay_sub (k i j : ℕ) : delay k (i+1) j = delay k i j - span k := by
  rw [delay,delay,tick_succ]; ring
theorem delay_add (k i j : ℕ) : delay k i (j+1) = delay k i j + span k := by
  rw [delay,delay,tick_succ]; ring

structure Roster (k : ℕ) extends Large k where
  S : Finset ℕ
  T : ℕ → ℝ
  m : ℕ → Pt
  ν : ℕ
  count : ν = S.card
  nonempty : 1 ≤ ν
  size : (S.card:ℝ) ≤ M k^6
  upper : ∀ l ∈ S, T l ≤ poly k^3*radius k^2
  lower : ∀ l ∈ S, poly k^2*radius k^2/4 ≤ T l
  away : ∀ l ∈ S, smooth k ≤ T l
  axis : ∀ l ∈ S, (m l).2 = 0
  near : ∀ l ∈ S, (m l).1^2 ≤ 2*T l
  cap : ∀ j, ∀ x : Pt, floor k +
    ∑ l ∈ S.filter (fun l => smooth k ≤ T l - tick k j),
      norming^2*G (T l-tick k j) (m l) x ≤ poly k^10

namespace Roster
variable (r : Roster k) {l : ℕ}

def board (j : ℕ) : Mix ℕ where
  S := r.S.filter (fun l => smooth k ≤ r.T l - tick k j)
  τ l := r.T l-tick k j
  m := r.m
  e := floor k
  B := norming^2
  pos := floor_pos _
  large := sq_pos_of_pos norming_pos
  time _ h := (smooth_pos _).trans_le (mem_filter.mp h).2
  axis l h := r.axis l (mem_filter.mp h).1

@[simp] theorem alive : l ∈ (r.board j).S ↔ l ∈ r.S ∧ smooth k ≤ r.T l - tick k j :=
  mem_filter

theorem list (j : ℕ) : (r.board j).S ⊆ r.S := filter_subset _ _

theorem active (j : ℕ) : Active k (r.board j) := by
  refine ⟨?_,fun i hi => (r.alive.mp hi).2,rfl,rfl⟩
  exact (show (↑(r.board j).S.card:ℝ) ≤ r.S.card by exact_mod_cast card_le_card (r.list j)).trans r.size

theorem initial : (r.board 0).S = r.S := by
  ext i
  simp only [alive,tick_zero,sub_zero]
  exact and_iff_left_of_imp (r.away i)

theorem expired : (r.board (rounds k)).S = ∅ := by
  ext i
  simp only [alive,notMem_empty,iff_false]
  rintro ⟨hi,hu⟩
  unfold tick at hu
  linarith only [r.upper i hi,r.toLarge.rounds_bound.1,hu,smooth_pos k]

theorem nested (h : i ≤ j) : (r.board j).S ⊆ (r.board i).S := by
  intro l hl
  rw [alive] at hl ⊢
  exact ⟨hl.1,hl.2.trans (sub_le_sub_left (tick_mono h k) _)⟩

theorem rolled (i j l : ℕ) :
    delay k i j + (r.board j).τ l = smooth k + (r.board i).τ l := by
  change _ + (r.T l-tick k j) = _ + (r.T l-tick k i)
  unfold delay;ring

theorem shift_one (i l : ℕ) :
    (r.board (i+1)).τ l = (r.board i).τ l-span k := by
  change r.T l-tick k (i+1) = _
  rw [tick_succ,sub_add_eq_sub_sub];rfl

theorem bound (j : ℕ) (x : Pt) : (r.board j).raw 0 x ≤ poly k^10 := by
  simp only [Mix.raw,zero_add]
  exact r.cap j x

def total (i : ℕ) (x : Pt) := (r.board i).raw (smooth k) x
def fee (i : ℕ) (x : Pt) := (r.board i).rate (smooth k) x
def grad (i : ℕ) (x : Pt) := velocity (r.board i) k x
def kernel (i l : ℕ) (x : Pt) := norming^2*G (smooth k+(r.board i).τ l) (r.m l) x

theorem total_eq (i : ℕ) (x : Pt) : r.total i x = floor k+∑ l ∈ (r.board i).S, r.kernel i l x :=
  rfl

theorem total_hi (i : ℕ) (x : Pt) : r.total i x ≤ poly k^10 := by
  have a := H_mono (smooth_pos k) x ((r.board i).nice le_rfl) (Nice.const _) (r.bound i)
  rw [(r.board i).smooth (smooth_pos k) le_rfl,add_zero,H_const (smooth_pos _)] at a
  exact a

theorem total_floor (i : ℕ) (x : Pt) : floor k ≤ r.total i x :=
  (r.board i).floor (smooth_pos _).le _
theorem total_pos (i : ℕ) (x : Pt) : 0 < r.total i x := (floor_pos _).trans_le (r.total_floor i x)

theorem kernel_pos (i : ℕ) (hl : l ∈ (r.board i).S) (x : Pt) : 0 < r.kernel i l x :=
  mul_pos (sq_pos_of_pos norming_pos) (G_pos ((r.board i).posT (smooth_pos _).le hl) ..)

theorem fee_eq (i : ℕ) (x : Pt) : r.fee i x =
    ∑ l ∈ (r.board i).S, r.kernel i l x/(r.board i).τ l := by
  unfold fee Mix.rate
  apply sum_congr rfl
  intro l _
  change norming^2/_*G _ (r.m l) x = _
  unfold kernel
  ring

theorem fee_nonneg (i : ℕ) (x : Pt) : 0 ≤ r.fee i x :=
  (r.board i).rate_nonneg (smooth_pos _).le _

end Roster
end BorderRank.Exceptional.Line
