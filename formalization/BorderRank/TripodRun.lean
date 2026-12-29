import BorderRank.TripodOptions

/-! # Replication and the per-slot estimate of Appendix A

The inputs to this lemma are the finite price comparisons made at a group.
A run keeps the actual price and already reserved charges. At the end of
a level it may replicate all accumulated data, with no uniformity requirement
on the choices of the retained terms at different groups.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace BorderRank.Tripod
open Real

theorem bits_logb {z : ℝ} (hz : 0 < z) : bits (logb 2 z) = z :=
  Real.rpow_logb (by norm_num) (by norm_num) hz

theorem logb_bits (s : ℝ) : logb 2 (bits s) = s :=
  Real.logb_rpow (by norm_num) (by norm_num)

/-- Charges in the second branch multiply every off-diagonal weight by
the same amount. -/
theorem offSum_scale {J : ℕ} (x : ℝ) (d : Fin J → Fin J → ℝ) :
    offSum (fun i j => bits (x+d i j)) = bits x * offSum (fun i j => bits (d i j)) := by
  simp [offSum,bits_add, Finset.mul_sum,mul_ite]

/-- A run has k full levels left after the current g groups. The current number of ordinary
slots is n and p is the base-two log price less the charges already
allocated. At a group the separate objects are the full sum F and the
terms U i j for i ≠ j. The bound at the leaves is per ordinary slot. -/
inductive Run (m J : ℕ) (B : ℝ) : ℕ → ℕ → ℕ → ℝ → Prop where
  | done {n : ℕ} {p : ℝ} (limit : p ≤ n * B) : Run m J B 0 0 n p
  | replicate {k n : ℕ} {p : ℝ}
      (next : Run m J B k n (21*m*n) (21*m*p)) : Run m J B (k+1) 0 n p
  | group {k g n : ℕ} {p l R W : ℝ} (positive : 0 < W) (account : p = logb 2 W - R)
      (F : (ℕ → Fin J → Fin 23) → ℝ)
      (U : (ℕ → Fin J → Fin 23) → Fin J → Fin J → ℝ)
      (lower : ∀ w, W * bits (2*m*l + 0.4197*m) < F w + offSum (U w))
      (full : ∀ w, 0 < F w → Run m J B k g n (logb 2 (F w) - R - 2*m*l - 0.3795*m))
      (mixed : ∀ w i j, i ≠ j → 0 < U w i j →
          Run m J B k g n
            (logb 2 (U w i j) - R - 2*m*l - mixedCharge m (agreements m w i j))) :
      Run m J B k (g+1) n p

private theorem weight_of_log {v r : ℝ} (h : 0 < v → logb 2 v ≤ r) :
    v ≤ bits r := by
  by_cases p : 0 < v
  · exact (Real.logb_le_iff_le_rpow (by norm_num) p).mp (h p)
  · exact le_trans (le_of_not_gt p) (bits_pos _).le

theorem Run.bound {m J k g n : ℕ} {p B : ℝ} (hm : 10000 ≤ (m:ℝ))
    (hJ : (J:ℝ)^2 ≤ bits m) (r : Run m J B k g n p) :
    p + gain * (n * (k:ℝ)/21 + m * (g:ℝ)) ≤ n * B := by
  induction r with
  | done limit => simpa using limit
  | @replicate k n p _ ih =>
    push_cast at ih ⊢
    apply le_of_mul_le_mul_left _ (show 0 < 21 * (m:ℝ) by linarith)
    linarith only [ih]
  | @group k g n p l R W pos account F U lower _ _ hfull hmix =>
    obtain ⟨w, hw⟩ := mixed_bound m J hJ
    let L : ℝ := n*B - gain * (n * (k:ℝ)/21 + m * (g:ℝ)) + R + 2*m*l
    have ff : F w ≤ bits (L+0.3795*m) := by
      apply weight_of_log
      intro f
      unfold L
      linarith only [hfull w f]
    have mix : offSum (U w) ≤ bits L * bits (0.378*m) := by
      have lo := mul_le_mul_of_nonneg_left hw (bits_pos L).le
      rw [← offSum_scale] at lo
      refine le_trans (offSum_le ?_) lo
      intro i j ne
      apply weight_of_log
      intro f
      unfold L
      linarith only [hmix w i j ne f]
    have b : W * bits (2*m*l + 0.4197*m) < bits (L+0.3796*m) := by
      rw [bits_add L] at ff ⊢
      apply lt_of_lt_of_le (lower w)
      apply le_trans (add_le_add ff mix)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (options_bound hm) (bits_pos L).le
    rw [← bits_logb pos, ← bits_add] at b
    have slope := lt_of_not_ge (fun h => b.not_ge (bits_mono h))
    unfold L at slope
    unfold gain at slope ⊢
    push_cast
    linarith only [slope,account]

end BorderRank.Tripod
