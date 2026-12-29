import BorderRank.ShapeShift

/-! Stopping at a dyadic scale in the transition region. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {W s C A B : ℝ} {k : ℕ}

def duration (W s : ℝ) := ⌈(W+log (W/s)/2)/log 2⌉₊

theorem time_pos (k : ℕ) : 0 < time k := by
  have p := log_pos (by norm_num : (1:ℝ)<2)
  unfold time Clock.R
  positivity

theorem next (k : ℕ) : time (k+1) = 2 * time k := by
  unfold time Clock.R
  rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

theorem stopping (hs : 1 ≤ s) (hw : 2*s ≤ W) :
    W ≤ duration W s * log 2 ∧
    W-s-1 ≤ Phase.paid (duration W s * log 2) s ∧
    (2:ℝ)^duration W s ≤ 2 * exp W * √(W/s) := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have ps : 0 < s := by linarith
  have pw : 0 < W := by linarith
  have t : 1 ≤ W/s := (one_le_div ps).mpr (by linarith)
  have ht := log_nonneg t
  have l : W+log (W/s)/2 ≤ duration W s * log 2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have u : duration W s * log 2 < W+log (W/s)/2+log 2 := by
    have a := (lt_div_iff₀ hp).mp (show (duration W s:ℝ)-1 < (W+log (W/s)/2)/log 2 by
      unfold duration
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ (W+log (W/s)/2)/log 2 by positivity)])
    linarith
  refine ⟨by linarith,?_,?_⟩
  · rw [log_div pw.ne' ps.ne'] at u l ht
    have z := log_le_log (by linarith : 0 < duration W s * log 2)
      (by linarith [Clock.logtwo.2, log_le_sub_one_of_pos pw,log_nonneg hs] :
        duration W s * log 2 ≤ 4*W)
    rw [log_mul (by norm_num) pw.ne',show log 4 = 2*log 2 by
      rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]; ring] at z
    unfold Phase.paid
    linarith [Clock.logtwo.2]
  have h := (exp_lt_exp.mpr u).le
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),exp_add,exp_add,
    exp_log (by norm_num : (0:ℝ)<2),show exp (log (W/s)/2) = √(W/s) by
      rw [sqrt_eq_rpow,rpow_def_of_pos (by positivity)];congr 1;ring] at h
  exact h.trans_eq (by ring)

theorem pick {k₀ : ℕ} (hb : time k₀ ≤ B) : ∃ k, k₀ ≤ k ∧ time k ≤ B ∧ B < 2*time k := by
  have ex : ∃ n : ℕ, B < time (k₀+n) := by
    obtain ⟨j,hj⟩ := exists_nat_gt (B/log 2)
    have p := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp hj
    refine ⟨j,p.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by linarith [Clock.logtwo.1]))⟩
    unfold Clock.R
    exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by decide) (by omega))
  let n := Nat.find ex
  have h : B < time (k₀+n) := Nat.find_spec ex
  have p : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e,add_zero] at h; linarith
  refine ⟨k₀+(n-1),by omega,le_of_not_gt (Nat.find_min ex (show n-1 < n by omega)),?_⟩
  rw [← next,show k₀+(n-1)+1 = k₀+n by omega]
  exact h

theorem reserve_small (hk : 200 ≤ k) : reserve k ≤ √(time k) := by
  have v : 10000000*k^2 ≤ Clock.R k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      unfold Clock.R at *
      rw [pow_succ' 2 k]
      nlinarith
  have l : log (Clock.R k) ≤ k := by
    unfold Clock.R
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact mul_le_of_le_one_right (by positivity) Clock.logtwo.2
  apply (mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2200 by norm_num)).trans
  apply Real.le_sqrt_of_sq_le
  unfold time
  have a : (10000000:ℝ)*k^2 ≤ Clock.R k := by exact_mod_cast v
  linarith only [a,mul_le_mul_of_nonneg_left Clock.logtwo.1 (Nat.cast_nonneg (Clock.R k)),
    sq_nonneg (k:ℝ)]

theorem large_time (Y : ℝ) : ∃ k₀ : ℕ, 200 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    1 ≤ time k ∧ Y ≤ √(time k) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (Y^2)
  refine ⟨max 200 j,le_max_left _ _,?_⟩
  intro k hk
  have e : (10000:ℝ)*k ≤ Clock.R k := by exact_mod_cast Clock.large (show 200 ≤ k by omega)
  have a := mul_le_mul_of_nonneg_left Clock.logtwo.1 (Nat.cast_nonneg (Clock.R k))
  have b : (200:ℝ) ≤ k := by exact_mod_cast (show 200 ≤ k by omega)
  have d : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
  unfold time
  exact ⟨by linarith,Real.le_sqrt_of_sq_le (by linarith)⟩

end BorderRank.Steering.Edge
