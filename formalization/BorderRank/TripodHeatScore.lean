import BorderRank.TripodHeatWindow

/-! Maximizing over the remaining deadlines. At a positive score each
deadline in a maximizing sublist contributes more than it costs. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

def candidate (f T : ℕ → ℝ) (b r D : ℝ) (I : Finset ℕ) :=
  if I.Nonempty ∧ ∀ i ∈ I, b ≤ T i then score I f T b r D else 0

def best (S : Finset ℕ) (f T : ℕ → ℝ) (b r D : ℝ) :=
  S.powerset.sup' (powerset_nonempty S) (candidate f T b r D)

variable {S I : Finset ℕ} {f T : ℕ → ℝ} {b r D : ℝ}

structure Eligible (I : Finset ℕ) (f T : ℕ → ℝ) (b : ℝ) : Prop where
  base : 1 ≤ b
  nonempty : I.Nonempty
  costs : ∀ i ∈ I, 1 ≤ f i
  times : ∀ i ∈ I, b ≤ T i

theorem best_nonneg (S : Finset ℕ) (f T : ℕ → ℝ) (b r D : ℝ) : 0 ≤ best S f T b r D := by
  have h := le_sup' (candidate f T b r D) (mem_powerset.mpr (empty_subset S))
  apply le_trans _ h
  simp [candidate]

theorem score_le (hi : I.Nonempty) (hI : I ⊆ S) (ht : ∀ i ∈ I, b ≤ T i) :
    score I f T b r D ≤ best S f T b r D := by
  have eq : score I f T b r D = candidate f T b r D I := (ite_eq_left ⟨hi,ht⟩).symm
  exact eq.le.trans (le_sup' _ (mem_powerset.mpr hI))

namespace Eligible
variable (a : Eligible I f T b)
include a
theorem fp {i : ℕ} (hi : i ∈ I) : 0 < f i := zero_lt_one.trans_le (a.costs i hi)
theorem tp {i : ℕ} (hi : i ∈ I) : 0 < T i := zero_lt_one.trans_le (a.base.trans (a.times i hi))
theorem bp (r : ℝ) : 0 < baseSum I f T r :=
  sum_pos (fun i hi => mul_pos (by have := a.fp hi; positivity) (G_pos (a.tp hi) _)) a.nonempty

theorem reserve_le (lo : Reserve) (hr : 0 ≤ r) :
    -(baseSum I f T r)/10 ≤ reserveSum I f T b r := by
  rw [baseSum,← sum_neg_distrib,sum_div]
  apply sum_le_sum
  intro i hi
  have h := lo a.base (a.times i hi) hr
  have hv := mul_pos (mul_pos (coeff_pos (zero_lt_one.trans_le a.base)) (dec_pos (a.tp hi)))
    (H_pos (a.tp hi) r)
  rw [← mul_neg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem cap (lo : Reserve) (hr : 0 ≤ r) (hp : 0 < D) : score I f T b r D ≤ 1 := by
  have h : -(1/10) ≤ (reserveSum I f T b r+D)/baseSum I f T r := by
    rw [le_div_iff₀ (a.bp r)]
    linarith only [a.reserve_le lo hr,hp]
  unfold score
  linarith only [h]

theorem ratio (hs : 0 < score I f T b r D) : reserveSum I f T b r+D < baseSum I f T r := by
  apply (div_lt_one (a.bp r)).mp
  unfold score at hs
  linarith only [hs]

theorem excess (lo : Reserve) (hr : 0 ≤ r) (hs : 0 < score I f T b r D) :
    D ≤ 2*baseSum I f T r := by
  linarith only [a.reserve_le lo hr,a.ratio hs,a.bp r]

theorem hot (hp : 0 < D) (hs : 0 < score I f T b r D)
    (hI : I ⊆ S) (he : best S f T b r D = score I f T b r D) :
    ∀ i ∈ I, Hot b (T i) r := by
  intro i hi
  by_contra bad
  let w := 1/f i^2
  have hw : 0 < w := by have := a.fp hi; unfold w; positivity
  have h₁ : w*G (T i) r + baseSum (I.erase i) f T r = baseSum I f T r :=
    add_sum_erase I (fun j => 1/f j^2*G (T j) r) hi
  have h₂ : w*(coeff b*E b (T i) r) + reserveSum (I.erase i) f T b r =
      reserveSum I f T b r :=
    add_sum_erase I (fun j => 1/f j^2*(coeff b*E b (T j) r)) hi
  have h₃ : w*G (T i) r ≤ w*(coeff b*E b (T i) r) :=
    mul_le_mul_of_nonneg_left (not_lt.mp bad) hw.le
  have h₄ : 0 < w*G (T i) r := mul_pos hw (G_pos (a.tp hi) _)
  have hr := a.ratio hs
  have hn : (I.erase i).Nonempty := by
    by_contra h
    have hu := not_nonempty_iff_eq_empty.mp h
    have hb : baseSum (I.erase i) f T r = 0 := by simp [hu,baseSum]
    have he' : reserveSum (I.erase i) f T b r = 0 := by simp [hu,reserveSum]
    linarith only [h₁,h₂,h₃,hr,hb,he',hp]
  have a' : Eligible (I.erase i) f T b := ⟨a.base,hn,
    fun j hj => a.costs _ (mem_erase.mp hj).2,fun j hj => a.times _ (mem_erase.mp hj).2⟩
  have h₅ : (reserveSum (I.erase i) f T b r+D)/baseSum (I.erase i) f T r <
      (reserveSum I f T b r+D)/baseSum I f T r := by
    rw [div_lt_div_iff₀ (a'.bp r) (a.bp r)]
    have h₆ : reserveSum (I.erase i) f T b r+D ≤ reserveSum I f T b r+D-w*G (T i) r := by
      linarith only [h₂,h₃]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₆ (a.bp r).le)
    rw [show baseSum (I.erase i) f T r = baseSum I f T r-w*G (T i) r by linarith only [h₁]]
    linarith only [mul_lt_mul_of_pos_left hr h₄]
  have h₆ := (score_le hn ((erase_subset i I).trans hI) a'.times).trans he.le
  unfold score at h₆
  linarith only [h₅,h₆]

end Eligible

theorem active (hb : 1 ≤ b) (hf : ∀ i ∈ S, 1 ≤ f i)
    (hs : 0 < best S f T b r D) :
    ∃ I ⊆ S, Eligible I f T b ∧ best S f T b r D = score I f T b r D := by
  obtain ⟨I,hI,hi⟩ := exists_mem_eq_sup' (powerset_nonempty S) (candidate f T b r D)
  have hsub := mem_powerset.mp hI
  change best S f T b r D = candidate f T b r D I at hi
  unfold candidate at hi
  split at hi
  · rename_i a
    exact ⟨I,hsub,⟨hb,a.1,fun i h => hf i (hsub h),a.2⟩,hi⟩
  · linarith

end BorderRank.Tripod.Capped.Heat
