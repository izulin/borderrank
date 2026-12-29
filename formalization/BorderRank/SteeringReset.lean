import BorderRank.SteeringFront
import BorderRank.SteeringSlack

/-! The nominal reader ratio at a change of scale can be rounded up,
keeping the exact integer invariant on each new stage. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 3000
noncomputable section
namespace BorderRank.Steering.Frame
open Real Resize

variable {d k j r a : ℕ}

def rounded (a : ℕ) := (a+2^30-1)/2^30

theorem rounded_spec (a : ℕ) : a ≤ rounded a * 2^30 ∧ rounded a * 2^30 < a+2^30 := by
  unfold rounded; omega

theorem rounded_bounds (lo : 2*(2*r)^30 ≤ a) (hi : a ≤ 4*(2*r)^30) :
    2*r^30 ≤ rounded a ∧ rounded a ≤ 4*r^30 := by
  rw [mul_pow] at lo hi
  have := rounded_spec a
  omega

theorem rounded_near (hr : 2^200 ≤ r) (lo : 2*(2*r)^30 ≤ a) :
    near (2*r) (rounded a * (r:ℝ)^200) (a / (2:ℝ)^30 * (r:ℝ)^200) := by
  have hp : 1 ≤ r := by omega
  have h₁ : (2*r)^3*2^30 ≤ a := by
    rw [mul_pow]
    have h₂ := absorb hp (by omega : 8*2^30 ≤ r) (by decide : 3 < 30)
    rw [mul_pow] at lo
    omega
  have h₂ := rounded_spec a
  have h₃ := Nat.mul_le_mul_left ((2*r)^3) h₂.2.le
  have h₄ : (rounded a * 2^30)*(2*r)^3 ≤ a*(2*r)^3 + a := by
    rw [mul_comm a ((2*r)^3),mul_comm (rounded a*2^30)]
    rw [mul_add] at h₃
    exact h₃.trans (Nat.add_le_add_left h₁ _)
  have h₅ := Clock.approx_near (by omega : 1 ≤ 2*r) h₄
    ((Nat.mul_le_mul_right _ h₂.1).trans (Nat.le_add_right _ _))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₅
  have he : (rounded a * (r:ℝ)^200) =
      (rounded a * (2:ℝ)^30) * ((r:ℝ)^200/2^30) := by ring
  rw [he]
  unfold near
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right h₅.1 (by positivity : 0 ≤ (r:ℝ)^200/2^30))
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_right h₅.2 (by positivity : 0 ≤ (r:ℝ)^200/2^30))
    exact le_of_eq (by ring)

theorem high_near (hr : 2^200 ≤ r) :
    near (2*r) (((r^200 + 2*2^2200:ℕ):ℝ)) ((r:ℝ)^200) := by
  have hp : 1 ≤ r := by omega
  have h : (2*2^2200)*(2*r)^3 ≤ r^200 := by
    have q : (2*2^2200)*2^3 ≤ r^12 :=
      (by decide : 2*2^2200*2^3 ≤ ((2:ℕ)^200)^12).trans (Nat.pow_le_pow_left hr 12)
    rw [mul_pow,← mul_assoc]
    apply (Nat.mul_le_mul_right _ q).trans
    rw [← pow_add]
    exact Resize.grow hp (by decide)
  rw [← Nat.cast_pow]
  apply Clock.approx_near (by omega)
  · rw [add_mul];exact Nat.add_le_add_left h _
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem aux_small (hr : 2^200 ≤ r) (ha : a ≤ 4*r^30) :
    a*r^200+(r^200+2*2^2200) ≤ (2*r)^240 := by
  have hp : 1 ≤ r := by omega
  have q : 2*2^2200 ≤ r^12 :=
    (by decide : 2*2^2200 ≤ ((2:ℕ)^200)^12).trans (Nat.pow_le_pow_left hr 12)
  have b : a*r^200 ≤ 4*r^230 := by
    apply (Nat.mul_le_mul_right _ ha).trans
    exact le_of_eq (by ring)
  have h := absorb hp (by omega : 6 ≤ r) (by decide : 230 < 240)
  have h₁ := Resize.grow hp (by decide : 200 ≤ 230)
  have h₂ := Resize.grow hp (by decide : 12 ≤ 230)
  apply le_trans _ (Nat.pow_le_pow_left (by omega : r ≤ 2*r) 240)
  apply le_trans _ h
  apply (Nat.add_le_add b (Nat.add_le_add h₁ (q.trans h₂))).trans
  exact le_of_eq (by ring)

def reset (A : Frame d (k+1)) : Frame d k :=
  ⟨rounded A.a,0,Clock.R k^200,rounded A.a*Clock.R k^200,A.σ+reduction (Clock.R (k+1))⟩

theorem R_succ (k : ℕ) : Clock.R (k+1) = 2*Clock.R k := pow_succ' _ _

theorem reset_valid {A : Frame d (k+1)} (hk : 200 ≤ k)
    (hj : Clock.R (k+1) ≤ d+j)
    (h : A.Valid j (Clock.R (k+1)))
    (ha : 2*D d (k+1) j^30 ≤ A.a)
    (hs : A.σ + reduction (Clock.R (k+1)) ≤ cap d j (Clock.R (k+1))) :
    A.reset.Valid j (Clock.R (k+1)) := by
  have hr := Clock.large hk
  have hr' : 0 < Clock.R k := by unfold Clock.R;positivity
  have l := h.hi
  rw [D,min_eq_right hj,R_succ] at ha l
  have b := rounded_bounds ha l
  refine ⟨Clock.Sizes.initial _ _,?_,?_,?_,hs⟩
  · change 0+(Clock.R (k+1)-Clock.R k)*(2*Clock.R k^6) ≤ _
    rw [R_succ,show 2*Clock.R k-Clock.R k=Clock.R k by omega,zero_add]
    rw [show Clock.R k*(2*Clock.R k^6)=2*Clock.R k^7 by ring]
    omega
  · exact (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 2*Clock.R k^30).trans b.1
  · rw [R_succ] at hj
    rw [D,min_eq_right (by omega)]
    exact b.2

theorem reset_wire {A : Frame d (k+1)} (ha : 1 ≤ A.a) :
    A.reset.width ≤ A.width + 30*log 2 - reduction (Clock.R (k+1)) := by
  have h := (rounded_spec A.a).1
  have hp : 0 < rounded A.a := by omega
  have u := log_le_log (by positivity : (0:ℝ) < A.a)
    (by exact_mod_cast h : (A.a:ℝ) ≤ rounded A.a * (2:ℝ)^30)
  rw [log_mul (by positivity) (by positivity),log_pow] at u
  norm_num at u
  simp only [width,reset]
  linarith

end BorderRank.Steering.Frame
