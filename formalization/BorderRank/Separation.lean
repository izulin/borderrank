import BorderRank.Spectral
import BorderRank.TripodEscape

/-! From comparison trees and auxiliary labels to the square bound. -/
namespace BorderRank
noncomputable section
open Tripod Real
universe u
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K]

theorem conv_br (Y : Tensor K) (r : ℕ) :
    Conv (br (batch r Y)) (unitTensor K 1) r Y :=
  (Deg.swap _ _).trans ((Deg.one _).trans (realizes _))

theorem exp_pos_tripod : 0 < exponent :=
  lt_trans (by norm_num) exponent_gt

theorem Contact.total (s : Contact K symmetric) {r n : ℕ} (hn : 0 < n) :
    r * (n:ℝ)^(9/4:ℝ) ≤ br (batch r (square K n)) := by
  have h := s.le_br (batch r (square K n))
  rwa [s.copies,s.square_price hn] at h

theorem Contact.strict {h : Arms} (s : Contact K h) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    (runs : s.system.ShiftRuns h) {C : ℝ} (labels : s.system.Labels h.A C)
    {lam : ℝ}
    (hs : ∀ {T : Type (max 1 u)} (S : System T) {A t : ℝ},
      0 < A → A ≤ t → S.Escape A t exponent escapeFactor → S.Labels A C →
      ∀ {a b : ℕ} {X Y : T}, 0 < b → b ≤ a → 0 < S.f X → 0 < S.f Y →
        S.conv a X b Y → S.gap Y = 1 →
        (1+lam*(log ((a:ℝ)/b)/(1/A^2+log b)))^exponent ≤ a*S.f X/(b*S.f Y))
    {r : ℕ} (hr : 0 < r) {Y : Tensor K} (fy : 1 ≤ s.f Y) (gy : s.gap Y = 1) :
    (1+lam*(log ((br (batch r Y):ℝ)/r)/(1/h.A^2+log r)))^exponent ≤
      (br (batch r Y):ℝ)/(r*s.f Y) := by
  have hx : 0 < s.f (unitTensor K 1) := by rw [s.diag]; norm_num
  have hY : 0 < s.f Y := by linarith
  have hab : r ≤ br (batch r Y) := by
    have t := s.le_br (batch r Y)
    rw [s.copies] at t
    exact_mod_cast le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) fy) t
  have hesc : s.system.Escape h.A h.t exponent escapeFactor := s.system.escape h hu hv runs
  have l := hs s.system h.Apos h.A_le_t hesc labels (X := unitTensor K 1)
    (Y := Y) hr hab hx hY (conv_br Y r) gy
  change _ ≤ _ * s.f (unitTensor K 1) / (r * s.f Y) at l
  simpa only [s.diag,Nat.cast_one,mul_one] using l

theorem square_batch {C : ℝ} (hc : 0 < C) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] (s : Contact K symmetric),
      s.system.ShiftRuns symmetric → s.system.Labels symmetric.A C →
      ∀ n r : ℕ, 0 < n → 0 < r →
      r * (n:ℝ)^(9/4:ℝ) * (1+l*(log n/(1+log r)))^exponent ≤
        br (batch r (square K n)) := by
  obtain ⟨lam,hlam,hs⟩ := strict_conversion.{max 1 u} exp_pos_tripod escapeFactor_pos hc
  refine ⟨lam*(9/4)/64,by positivity,?_⟩
  intro K inst s runs labels n r hn hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have np : (0:ℝ) < n := by positivity
  have n₁ := Real.one_le_rpow hn' (show (0:ℝ) ≤ 9/4 by norm_num)
  have t := s.strict (le_refl _) (le_refl _) runs labels hs hr
    (Y := square K n) (by rw [s.square_price hn]; exact n₁) (s.mm_gap hn hn hn)
  rw [s.square_price hn,symmetric_A] at t
  have e : 9/4 * log (n:ℝ) ≤ log ((br (batch r (square K n)) : ℝ)/r) := by
    rw [← log_rpow np]
    exact log_le_log (by positivity) ((le_div_iff₀ hr').mpr (by
      rw [mul_comm]; exact s.total hn))
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity)).mp
  apply le_trans _ t
  apply Real.rpow_le_rpow (by have := log_natCast_nonneg n; have := log_natCast_nonneg r; positivity)
    _ exp_pos_tripod.le
  gcongr 1
  have lr := log_natCast_nonneg r
  have ln := log_natCast_nonneg n
  rw [show 1 / ((1:ℝ)/8)^2 = 64 by norm_num]
  calc
    _ = lam * (9/4 * log (n:ℝ) / (64*(1+log r))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div₀ (by linarith) e (by positivity) (by linarith)) hlam.le

end
end BorderRank

namespace BorderRank
noncomputable section
open Tripod Real

/-- Absorb the absolute coefficient by spending half the exponent surplus. -/
def separationExponent := (exponent + 1/11550) / 2

theorem separationExponent_gt : (1:ℝ)/11550 < separationExponent := by
  unfold separationExponent
  linarith [exponent_gt]

theorem absorb {l : ℝ} (hl : 0 < l) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      log (n:ℝ)^separationExponent ≤ (1+l*log (n:ℝ))^exponent := by
  let e := exponent - separationExponent
  have he : 0 < e := by unfold e separationExponent; linarith [exponent_gt]
  let T := ((l^exponent)⁻¹)^(1/e)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨⌈Real.exp T⌉₊,fun n hn => ?_⟩
  have hn' := (Nat.le_ceil (Real.exp T)).trans (Nat.cast_le.mpr hn)
  have np : (0:ℝ) < n := (Real.exp_pos T).trans_le hn'
  have ht' := (le_log_iff_exp_le np).mpr hn'
  have lp := ht.trans_le ht'
  have hv : (l^exponent)⁻¹ ≤ log (n:ℝ)^e := by
    have q := Real.rpow_le_rpow ht.le ht' he.le
    unfold T at q
    rwa [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ he.ne',rpow_one] at q
  calc
    _ ≤ l^exponent * ((log (n:ℝ))^e * (log (n:ℝ))^separationExponent) := by
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (by positivity)
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mp hv
    _ = (l*log (n:ℝ))^exponent := by
      rw [← Real.rpow_add lp,show e+separationExponent=exponent by unfold e; ring,
        Real.mul_rpow hl.le lp.le]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) exp_pos_tripod.le

universe u
theorem square_separation {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ {K : Type u} [Field K] (s : Contact K symmetric),
      s.system.ShiftRuns symmetric → s.system.Labels symmetric.A C →
      ∀ n : ℕ, N ≤ n →
      (n:ℝ)^(9/4:ℝ) * log (n:ℝ)^separationExponent ≤ br (square K n) := by
  obtain ⟨l,hl,all⟩ := square_batch.{u} hc
  obtain ⟨N,hN⟩ := absorb hl
  refine ⟨N+1,?_⟩
  intro K _ s runs labels n hn
  have t := all s runs labels n 1 (by omega) (by decide)
  simp only [Nat.cast_one, log_one, add_zero,div_one,one_mul,br_one] at t
  exact le_trans (mul_le_mul_of_nonneg_left (hN n (by omega)) (by positivity)) t

end
end BorderRank
