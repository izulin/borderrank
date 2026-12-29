import BorderRank.TrackingUpper

/-! Appendix K. The finite average reciprocal estimate in the symmetric
case, and selection of a best batch over the moving cap. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Finset Density
open scoped Classical
universe u

def cap (α C : ℝ) (j : ℕ) : ℝ := 2 ^ (C * (j:ℝ)^(2-2*α))

def ratio (F : Type u) [Field F] (α : ℝ) (j r : ℕ) :=
  r * price α (2^j) / cost F α (2^j) r

/-- Testing all choices of r is equivalent to averaging the maximum
because each range is finite. -/
def Average (F : Type u) [Field F] (α : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ M : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B →
    ∀ r : ℕ → ℕ, (∀ j ∈ Ico M (2*M), 1 ≤ r j ∧ r j ≤ B) →
      ∑ j ∈ Ico M (2*M), ratio F α j (r j) ≤
        L * M * (1 / (1 + scale α M) + √(log B / M))

def cheap (F : Type u) [Field F] (α C u : ℝ) (j : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ cap α C j ∧
    cost F α (2^j) r ≤ u * (r * price α (2^j) * (log ((2:ℝ)^j))^(α-1/2))

theorem cost_pos (F : Type u) [Field F] (α : ℝ) (j : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    0 < cost F α (2^j) r := by
  have hw : 0 < width α (2^j) := Nat.ceil_pos.mpr (by positivity)
  exact Nat.cast_pos.mpr ((show 0 < r * (2^j * 2^j) by positivity).trans_le
    (flatten_ac F r _ _ _ hw))

theorem cap_mono {C α : ℝ} (hc : 0 < C) (ha : α < 1) : Monotone (cap α C) := by
  intro m n h
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h)
      (by linarith)) hc.le)

theorem cap_pos {C : ℝ} (hc : 0 < C) (α : ℝ) (M : ℕ) :
    1 ≤ cap α C M := one_le_rpow (by norm_num) (by positivity)

/-- The two exponents are conjugate at the batch cap in Theorem 4.5. -/
theorem cap_scale {C α : ℝ} (hc : 0 < C) (ha : 1/2 < α) (hb : α < 1)
    {M B : ℕ} (hM : 1 ≤ M) (hB : (B:ℝ) ≤ cap α C (2*M)) (pB : 1 ≤ B) :
    scale α M * √(log B / M) ≤ √(2*C) := by
  have pm : 0 < (M:ℝ) := by positivity
  have pl : 0 ≤ log B := log_natCast_nonneg _
  have hc₂ : (2:ℝ)^(2-2*α) ≤ 2 :=
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := rpow_one _
  have lb : log B ≤ 2*C*(M:ℝ)^(2-2*α) := by
    have h := log_le_log (by positivity) hB
    unfold cap at h
    rw [log_rpow (by norm_num)] at h
    push_cast at h
    rw [mul_rpow (by norm_num) pm.le] at h
    refine h.trans ?_
    have hs := mul_le_mul hc₂ Steering.Clock.logtwo.2
      (show 0 ≤ log 2 by linarith [Steering.Clock.logtwo.1]) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ C*(M:ℝ)^(2-2*α) by positivity)]
  have he : scale α M ^ 2 * (M:ℝ)^(2-2*α) = M := by
    rw [scale,sq,← rpow_add pm,← rpow_add pm,
      show α-1/2+(α-1/2)+(2-2*α) = 1 by ring,rpow_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),← mul_div_assoc,
    div_le_iff₀ pm]
  linarith only [mul_le_mul_of_nonneg_left lb (sq_nonneg (scale α M)),
    congrArg (fun x : ℝ => 2*C*x) he]

theorem log_scale {α : ℝ} (ha : 1/2 < α) (hb : α < 1)
    {M j : ℕ} (hj : j < 2*M) :
    (log ((2:ℝ)^j))^(α-1/2) ≤ 2 * scale α M := by
  have h : (j:ℝ) ≤ 2*M := by exact_mod_cast hj.le
  have hl : log ((2:ℝ)^j) ≤ 2*M := by
    rw [log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) Steering.Clock.logtwo.2).trans h
  refine (rpow_le_rpow (log_nonneg (one_le_pow₀ (by norm_num))) hl
    (by linarith : 0 ≤ α-1/2)).trans ?_
  rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : α-1/2 ≤ 1)).trans (rpow_one 2).le

end BorderRank.Tracking
