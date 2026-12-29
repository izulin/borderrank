import BorderRank.SteeringShapeTensor

/-! The terminal polynomial length pays for the threshold product.
Its independent copies will later pay for the reserved first wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 3000
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real GoodPath.Shape
variable {g : Direction} {d k j n r : ℕ} {a : Sizes} {L Q : ℝ}

def scalars (g : Direction) (k : ℕ) := ⌈g.c * Clock.M k (Clock.R k)⌉₊

theorem size_at (h : GoodPath.Shape.Large g d k)
    (ha : Narrow g k (Clock.R k) a) (i : Fin 3) : scalars g k ≤ a i := by
  have hr := GoodPath.R_lower h.scale
  have hp : 0 < (Clock.R k:ℝ) := by linarith
  have err : (1:ℝ)/(16*(Clock.R k:ℝ)^4) ≤ g.c := by
    rw [div_le_iff₀ (by positivity)]
    have v := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith : (1:ℝ) ≤ Clock.R k) (by decide : 4 ≠ 0)) g.pos.le
    linarith [h.stage]
  have s : a i + a (i+1) + a (i+2) = Clock.M k (Clock.R k) + 1 := by
    have s := ha.1.2
    rw [Fin.sum_univ_three] at s
    fin_cases i <;> norm_num [Fin.reduceAdd] <;> omega
  have s' : (a i:ℝ) + a (i+1) + a (i+2) = Clock.M k (Clock.R k) + (1:ℝ) := by
    exact_mod_cast s
  have e : g.z i + g.z (i+1) + g.z (i+2) = 1 := by
    have e := g.total
    rw [Fin.sum_univ_three] at e
    fin_cases i <;> norm_num [Fin.reduceAdd] <;> linarith
  have lo : g.z (i+1)+g.z (i+2)+2*(1/(16*(Clock.R k:ℝ)^4)) ≤ 1-g.c := by
    linarith [g.lower i]
  apply Nat.ceil_le.mpr
  linarith only [s',ha.2 (i+1),ha.2 (i+2),
    mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) (Clock.M k (Clock.R k)))]

def reserve (k : ℕ) := 2200*log (Clock.R k)

theorem reserve_exact (k : ℕ) : exp (reserve k) = (Clock.R k:ℝ)^2200 := by
  have h : 0 < (Clock.R k:ℝ) := by unfold Clock.R;positivity
  rw [reserve,← exp_log h]
  rw [log_exp,← exp_nat_mul]
  norm_num

theorem length_pays (hk : 200 ≤ k) :
    exp (Clock.R k * log 2 - reserve k) ≤ 2 * Clock.M k (Clock.R k) := by
  have h := GoodPath.R_lower hk
  have hp : 0 < (Clock.R k:ℝ) := by linarith
  rw [exp_sub,reserve_exact,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc (2*(Clock.M k (Clock.R k):ℝ)),← pow_add,show 2200+2=2202 by decide,
    mul_assoc,Clock.M_value hk le_rfl]
  linarith only [mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (Clock.R k:ℝ)^2 by nlinarith) (show 0 ≤ (2:ℝ)^Clock.R k by positivity)]

def replicas (Q c L : ℝ) := ⌈2*Q*exp L/c⌉₊

theorem repeat_pays (hk : 200 ≤ k) (hq : 1 ≤ Q)
    {y : Triple} (he : (r:ℝ) ≤ Q*exp (y 1+y 2))
    (hp : y 1+y 2 ≤ Clock.R k * log 2 - reserve k + L) :
    r ≤ replicas Q g.c L * scalars g k := by
  have hq' : 0 < Q := by linarith
  have h := he.trans (mul_le_mul_of_nonneg_left (exp_monotone hp) hq'.le)
  rw [exp_add] at h
  have e : 2*Q*exp L ≤ replicas Q g.c L * g.c := (div_le_iff₀ g.pos).mp (Nat.le_ceil _)
  have t : g.c*Clock.M k (Clock.R k) ≤ scalars g k := Nat.le_ceil _
  have f : (r:ℝ) ≤ replicas Q g.c L * (scalars g k:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (length_pays hk) (exp_pos L).le) hq'.le,
      mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (Clock.M k (Clock.R k))),
      mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) (replicas Q g.c L))]
  exact_mod_cast f

variable {A : Frame d k} {x : Position}

theorem recovered (h : A.Valid j (Clock.R k)) (hr : 32 ≤ Clock.R k)
    {i : Fin 3} (hw : 1 ≤ actual A.width x i)
    (hu : actual A.width x i * A.K ≤ A.H*r) : exp (x.gain i - ceiling) ≤ 2*r := by
  have hp : 0 < A.H := by have := (useful h hr).1;omega
  have b : actual A.width x i * A.a ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm r]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ h.sizes.high).trans h.sizes.main)).trans hu
  have v : (1:ℝ) ≤ actual A.width x i := by exact_mod_cast hw
  have c : exp (A.width+x.gain i) ≤ 2*actual A.width x i := by
    have z : exp (A.width+x.gain i) < actual A.width x i + (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have ha := h.lo
  have z : x.gain i - ceiling ≤ (A.width+x.gain i)+log A.a := by
    unfold width;linarith [h.charge.trans (cap_max ..),Nat.cast_nonneg (α:=ℝ) d]
  apply (exp_monotone z).trans
  rw [exp_add,exp_log (by positivity)]
  apply (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by norm_num)

end BorderRank.Steering.Frame.Shape
