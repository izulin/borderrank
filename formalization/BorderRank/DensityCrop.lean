import BorderRank.DensityBatch

/-! # Appendix D. Passing from dyadic sizes to every integer -/

namespace BorderRank.Density
open Filter
noncomputable section

def logSize (N : ℕ) : ℝ := Real.log N / Real.log 2

theorem logSize_bounds {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N:ℝ) ≤ logSize N ∧ logSize N ≤ (Nat.log 2 N:ℝ)+1 := by
  have h₁ : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h₂ : (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := Real.log_le_log (by positivity) h₁
  have hb := Real.log_le_log (by exact_mod_cast hN) h₂
  rw [Real.log_pow] at ha hb
  push_cast at hb
  exact ⟨(le_div_iff₀ hp).mpr ha, (div_le_iff₀ hp).mpr hb⟩

theorem logSize_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with n hn
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hn

theorem crop_sandwich {w B : ℝ} {g R : ℕ → ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hR : Monotone R)
    (hdy : ∀ j : ℕ, 1 ≤ j → R (2^j) = Real.exp (w*j) * g j)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, (m:ℝ)^((1:ℝ)/2-δ) < g m)
    (hu : ∀ j : ℕ, 1 ≤ j → g j ≤ B * Real.sqrt j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(w / Real.log 2) * (logSize N)^((1:ℝ)/2-ε) ≤ R N ∧
      R N ≤ (N:ℝ)^(w / Real.log 2) * (logSize N)^((1:ℝ)/2+ε) := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 1, logSize_tendsto.eventually (eventually_ge_atTop 1),
    logSize_tendsto.eventually (hl _ hd),
    logSize_tendsto.eventually (loss_eventually_le_rpow (2*Real.exp w) hd),
    logSize_tendsto.eventually (loss_eventually_le_rpow (2*Real.exp w * B) hε)]
    with N hN hm hlo hsmall hbig
  let m := Nat.log 2 N
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := zero_lt_one.trans_le hmp
  obtain ⟨hlN,huN⟩ := logSize_bounds hN
  change (m:ℝ) ≤ logSize N at hlN
  change logSize N ≤ (m:ℝ) + 1 at huN
  have hpN := hp.trans_le hlN
  have heq : (N:ℝ)^(w / Real.log 2) = Real.exp (w * logSize N) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hN),logSize]
    congr 1
    ring
  have hsq : Real.sqrt ((m:ℝ)+1) ≤ 2*Real.sqrt m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hp.le]
  have he : Real.exp (w * logSize N) ≤ Real.exp (w*m) * Real.exp w := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have he' : Real.exp (w*((m+1:ℕ):ℝ)) ≤ Real.exp (w*logSize N) * Real.exp w := by
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
    nlinarith
  rw [heq]
  constructor
  · apply le_trans _ (hR (Nat.pow_log_le_self 2 (by omega : N ≠ 0)))
    rw [hdy _ hm, Real.rpow_sub hpN, ← Real.sqrt_eq_rpow]
    apply le_trans _ (mul_le_mul_of_nonneg_left hlo.le (by positivity))
    rw [Real.rpow_sub hp, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.exp (w*m)*Real.exp w * ((2 * Real.sqrt m) / (m:ℝ)^ε) :=
        mul_le_mul he (div_le_div₀ (by positivity) ((Real.sqrt_le_sqrt huN).trans hsq) (by positivity)
          (Real.rpow_le_rpow hp.le hlN hε.le)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [show (m:ℝ)^ε = ((m:ℝ)^(ε/2))^2 by
          rw [sq, ← Real.rpow_add hp, add_halves]]
        have h₀ : 2 * Real.exp w ≤ (m:ℝ)^(ε/2) := (max_le_iff.mp hsmall).1
        field_simp
        linarith only [mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (w*m)).le]
  · apply le_trans (hR (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)
    rw [hdy _ (by omega),Real.rpow_add hpN,← Real.sqrt_eq_rpow]
    have h₁ := hu (m+1) (by omega)
    rw [Nat.cast_succ] at h₁
    calc
      _ ≤ Real.exp (w*logSize N) * Real.exp w * (B * (2*Real.sqrt m)) :=
        (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hsq hB))
         (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right he' (by positivity))
      _ = Real.exp (w*logSize N) * (Real.sqrt m * (2 * Real.exp w * B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hlN)
        ((max_le_iff.mp hbig).1.trans (Real.rpow_le_rpow hp.le hlN hε.le)) (by positivity)
        (Real.sqrt_nonneg _)) (by positivity)

end
end BorderRank.Density
