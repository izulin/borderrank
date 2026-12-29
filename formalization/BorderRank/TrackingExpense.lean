import BorderRank.TrackingLaunch

/-! All state-rounding costs are paid with an exponentially small
fraction of the initial labels. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Steering
variable {Q : ℝ}

def CheapStart (D d : ℕ) (Q : ℝ) :=
  ∀ A : Arena, Tape A D → 4*A.L ≤ D → ∀ P : ℝ, D/2 ≤ P →
    (reserveCost A D:ℝ) ≤ exp (P-10^18) ∧
    (D:ℝ)^charges d * fee D (supply A D P Q) ≤ 1/(D:ℝ)^2

theorem eventually_small (r : ℕ) (C : ℝ) (pc : 0 < C) :
    ∀ᶠ D : ℕ in atTop, C*(D:ℝ)^r*exp (-(D:ℝ)/4) ≤ 1 := by
  filter_upwards [Density.loss_eventually_le_rpow (max (log C) 1) (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop ((4*(r+1))^2)] with D h hl
  rw [← sqrt_eq_rpow] at h
  have l : (4*((r:ℝ)+1))^2 ≤ D := by exact_mod_cast hl
  have p : 0 < (D:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)]
  have q : 4*((r:ℝ)+1) ≤ √D := (le_sqrt (by positivity) p.le).mpr l
  rw [← log_nonpos_iff (by positivity),log_mul (by positivity) (by positivity),
    log_mul pc.ne' (by positivity),log_pow,log_exp]
  have a : log C ≤ √D := (le_max_left _ _).trans ((le_max_left _ _).trans h)
  have b : log D ≤ √D := (by unfold Density.loss;linarith : log D ≤ Density.loss D).trans
    ((le_max_right _ _).trans h)
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r),sq_sqrt p.le,
    mul_le_mul_of_nonneg_right q (sqrt_nonneg (D:ℝ))]

theorem cheap_start (d : ℕ) (hq : 1 ≤ Q) :
    ∀ᶠ D : ℕ in atTop, CheapStart D d Q := by
  filter_upwards [eventually_small (charges d+666) 2 (by norm_num),
    eventually_small 604 (216*256^3*exp (10^18)) (by positivity)] with D h c
  intro A t l P p
  have pd := t.pos
  have u : 4*(A.L:ℝ) ≤ D := by exact_mod_cast l
  have a : (2:ℝ)^A.L * exp (-P) ≤ exp (-(D:ℝ)/4) := by
    conv_lhs =>
      lhs
      rw [← exp_log (by positivity : (0:ℝ)<2),← exp_nat_mul]
    rw [← exp_add,exp_le_exp]
    linarith only [p,u,mul_le_of_le_one_right (Nat.cast_nonneg A.L) Clock.logtwo.2]
  constructor
  · apply le_of_mul_le_mul_right _ (exp_pos (10^18 + -P))
    rw [← exp_add,show P-10^18 + (10^18+ -P)=0 by ring,exp_zero,exp_add]
    refine le_trans ?_ c
    unfold reserveCost
    rw [t.rate]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left a
      (show 0 ≤ (D:ℝ)^604 * exp (10^18) by positivity)]
  rw [le_div_iff₀ (by positivity),fee,supply,t.rate]
  push_cast
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (D:ℝ)^(charges d+666) by positivity)
  rw [pow_add] at b h
  field_simp
  linarith only [b,h,hq]

end BorderRank.Tracking
