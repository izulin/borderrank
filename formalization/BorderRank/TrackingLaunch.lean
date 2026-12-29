import BorderRank.TrackingDeliver

/-! Choosing an integral number of starting stations. Their total
cost is below twice the rounded output price. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
variable {P Q G : ℝ} {D d : ℕ} {A : Arena} {f : Scan.Pay}

def reserveCost (A : Arena) (D : ℕ) :=
  (2:ℕ)^A.L * A.r * (216*(D^100)^6) * (256*256*256)

def countIn (A : Arena) (D : ℕ) (P : ℝ) :=
  ⌈exp (P-10^18) / reserveCost A D⌉₊

def efficiency (Q : ℝ) (d : ℕ) :=
  exp (-(10^18)) / (216 * 256^3 * 10^12 * Q) * lossRatio^d * exp (-1)

theorem eff_pos (h : 0 < Q) (d : ℕ) : 0 < efficiency Q d := by
  unfold efficiency lossRatio
  positivity

theorem eff_small (h : 1 ≤ Q) (d : ℕ) : efficiency Q d ≤ 1 := by
  have hl : lossRatio ∈ Set.Icc (0:ℝ) 1 := by norm_num [lossRatio]
  unfold efficiency
  refine mul_le_of_le_one_left (exp_pos _).le ?_ |>.trans (exp_le_one_iff.mpr (by norm_num))
  apply mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl.1 hl.2) |>.trans
  rw [div_le_iff₀ (by positivity)]
  linarith [exp_le_one_iff.mpr (by norm_num : -(10^18:ℝ) ≤ 0)]

theorem label_cost (A : Arena) (G : ℝ) (D d m : ℕ) (f : Scan.Pay) :
    labels (initial A D G f d 0 origin) m 256 = m*reserveCost A D := by
  simp only [labels,initial,state,Run.cost,Allowed.poly_size,Nat.sub_zero,height,Nat.zero_mul,
    Nat.mul_zero,reserveCost]

namespace Tape
variable (p : Tape A D)
include p

theorem reserve_pos : 0 < reserveCost A D := by
  have h := p.pos
  have r : 0 < A.r := by have := p.high;omega
  unfold reserveCost
  positivity

theorem label_pos (P G : ℝ) (d : ℕ) (f : Scan.Pay) :
    0 < labels (initial A D G f d 0 origin) (countIn A D P) 256 := by
  rw [label_cost]
  exact Nat.mul_pos (Nat.ceil_pos.mpr (div_pos (exp_pos _) (Nat.cast_pos.mpr p.reserve_pos)))
    p.reserve_pos

theorem label_bound (G : ℝ) (d : ℕ) (f : Scan.Pay)
    (h : (reserveCost A D:ℝ) ≤ exp (P-10^18)) :
    (labels (initial A D G f d 0 origin) (countIn A D P) 256:ℝ) ≤ 2*exp (P-10^18) := by
  rw [label_cost,Nat.cast_mul]
  have r := Nat.cast_pos (α:=ℝ) |>.mpr p.reserve_pos
  have e : (countIn A D P:ℝ)*reserveCost A D < (exp (P-10^18)/reserveCost A D+1)*reserveCost A D :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) r
  rw [add_mul,div_mul_cancel₀ _ r.ne'] at e
  linarith

theorem initial_wire (G : ℝ) (d : ℕ) (f : Scan.Pay) (i : Fin 3) :
    (initial A D G f d 0 origin).w i ≤ 256*reserve D := by
  have h : (0:ℝ) < reserve D := by exact_mod_cast pow_pos p.pos 240
  simp only [initial,Node.w,state,actual,logReserve,Nat.cast_zero,zero_mul,
    sub_zero,origin,Pi.zero_apply,add_zero,exp_add,exp_log h]
  rw [← Nat.cast_le (α:=ℝ)]
  apply (Nat.floor_le (by positivity)).trans
  have hl : 4 ≤ 8*log 2 := by linarith [Clock.logtwo.1]
  have e := exp_le_exp.mpr hl
  rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)] at e
  push_cast
  linarith only [mul_le_mul_of_nonneg_left e h.le]

theorem first_payment (h : 0 < Q) (P : ℝ) (f : Scan.Pay) (d : ℕ)
    (hv : 0 ≤ A.value f d 0 origin) :
    efficiency Q d * A.value f d 0 origin ≤ countIn A D P *
      (initial A D (supply A D P Q) f d 0 origin).v := by
  have r : 0 < (reserveCost A D:ℝ) := Nat.cast_pos.mpr p.reserve_pos
  have u : exp (P-10^18) ≤ (countIn A D P:ℝ)*reserveCost A D :=
    (div_le_iff₀ r).mp (Nat.le_ceil _)
  have e := mul_le_mul_of_nonneg_right u (exp_pos (-P)).le
  rw [← exp_add,show P-10^18 + -P = -(10^18) by ring] at e
  unfold reserveCost at e
  push_cast at e
  have g : exp (-(10^18)) / (216*256^3*10^12*Q) ≤ countIn A D P * supply A D P Q := by
    unfold supply
    field_simp
    linarith only [e]
  have y : exp (-1) ≤ exp (-((A.L:ℝ)*A.r- ((↑(0*A.r:ℕ)):ℝ))*debit D) := by
    rw [exp_le_exp,Nat.zero_mul,Nat.cast_zero]
    linarith only [p.debit_le]
  simp only [initial,state,credit,efficiency]
  have b := mul_le_mul g y (exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) (supply_pos p P h).le)
  linarith only [mul_le_mul_of_nonneg_right b
    (mul_nonneg (by unfold lossRatio;positivity : 0 ≤ lossRatio^d) hv)]

end Tape
end BorderRank.Tracking
