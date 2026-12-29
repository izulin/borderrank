import BorderRank.TripodAgreement
import BorderRank.Tripod

/-! # The alternatives in Appendix A

The numerical margin is certified with rational inequalities. The shift
table in the mixed case is supplied by the finite agreement calculation.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tripod
open Real Finset

def bits (v : ℝ) := (2:ℝ)^v

theorem bits_add (s t : ℝ) : bits (s+t) = bits s * bits t :=
  Real.rpow_add (by norm_num) _ _

theorem bits_mono {s t : ℝ} (h : s ≤ t) : bits s ≤ bits t :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem bits_pos (s : ℝ) : 0 < bits s := Real.rpow_pos_of_pos (by norm_num) _

theorem bits_one : bits 1 = 2 := Real.rpow_one _

theorem bits_pow (s : ℝ) (n : ℕ) : bits (s*n) = bits s ^ n :=
  Real.rpow_mul_natCast (by norm_num) _ _

private theorem base_bound : bits 2.001 ≤ 4.004 := by
  rw [show (2.001 : ℝ) = 2 + 1/1000 by norm_num, bits_add]
  have h : bits (1/1000) ≤ 1 + 1/1000 := by
    apply (pow_le_pow_iff_left₀ (bits_pos _).le (by norm_num) (by decide : (1000:ℕ) ≠ 0)).mp
    rw [← bits_pow, show 1/(1000:ℝ) * ((1000:ℕ):ℝ) = 1 by norm_num, bits_one]
    have u := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/1000 by norm_num) 1000
    rw [show (1:ℝ)+((1000:ℕ):ℝ)*(1/1000)=2 by norm_num] at u
    exact u
  rw [show bits 2 = 4 by unfold bits; norm_num]
  linarith

private theorem column_bound : 1 + (bits 2.001 - 1)/23 ≤ bits (8/45) := by
  apply le_trans (b := 1 + ((4.004 : ℝ)-1)/23) (by linarith only [base_bound])
  apply (pow_le_pow_iff_left₀ (by norm_num) (bits_pos _).le (by decide : (45:ℕ) ≠ 0)).mp
  rw [← bits_pow, show (8:ℝ)/45 * ((45:ℕ):ℝ) = 8 by norm_num]
  unfold bits
  norm_num

/-- Extra charge of one mixed shift term, in bits. -/
def mixedCharge (m n : ℕ) : ℝ := -(4:ℝ)*m/5 + (2*n + 23*(m:ℝ)/2047^2)/0.9999

/-- Existence of shifts with total mixed weight at most 2^(0.378m).
No independence or distinctness condition is imposed on the chosen rows. -/
theorem mixed_bound (m J : ℕ) (hJ : (J:ℝ)^2 ≤ bits m) :
    ∃ w : ℕ → Fin J → Fin 23, offSum
      (fun i j => bits (mixedCharge m (agreements m w i j))) ≤ bits (0.378*m) := by
  have one : 1 ≤ bits 2.001 := Real.one_le_rpow (by norm_num) (by norm_num)
  obtain ⟨w,hw⟩ := agreement_bound 23 J m _ one
  rw [Nat.cast_ofNat] at hw
  refine ⟨w,?_⟩
  have per (n : ℕ) : bits (mixedCharge m n) ≤ bits 2.001 ^ n * bits (-0.79999*m) := by
    rw [← bits_pow, ← bits_add]
    apply bits_mono
    unfold mixedCharge
    norm_num
    linarith only [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) n]
  refine le_trans (offSum_le (g := fun i j =>
      bits 2.001 ^ agreements m w i j * bits (-0.79999*m)) (fun i j _ => per _)) ?_
  rw [offSum_mul]
  have hq : 0 ≤ 1+(bits 2.001-1)/23 := by linarith only [one]
  have wle := hw.trans (mul_le_mul hJ (pow_le_pow_left₀ hq column_bound m)
    (pow_nonneg hq _) (bits_pos _).le)
  refine le_trans (mul_le_mul_of_nonneg_right wle (bits_pos _).le) ?_
  rw [← bits_pow,← bits_add,← bits_add]
  apply bits_mono
  linarith only [Nat.cast_nonneg (α:=ℝ) m]

theorem full_at_zero (h : Arms) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) {s : ℝ}
    (hs : 0.9999 ≤ s) :
    (s * (h.Y+h.Z) + (1-s) * (h.X+h.Y+h.Z))/2 ≤ 0.37505 := by
  have eq := h.length
  have x := h.X_ge hu hv
  have t := h.t_le_third hu hv
  have u := mul_le_mul_of_nonneg_left t h.Xpos.le
  rw [mul_comm h.X, h.tX] at u
  linarith only [eq,x,u,mul_le_mul_of_nonneg_right hs h.Xpos.le]

/-- The endpoint interpolation covers the full option, including all later moves. -/
theorem full_bound {E₀ E₁ E₂₅₆ m : ℝ} (hm : 0 ≤ m)
    (left : E₀ ≤ 0.37505*m)
    (right : E₂₅₆ ≤ 9*m/8 + 23*m*(256/2047)^2/0.99)
    (convex : E₁ ≤ (255*E₀+E₂₅₆)/256) : E₁ ≤ 0.3795*m := by
  norm_num at right left convex ⊢
  linarith

theorem options_bound {m : ℝ} (hm : 10000 ≤ m) :
    bits (0.3795*m) + bits (0.378*m) ≤ bits (0.3796*m) := by
  calc
    _ ≤ bits (0.3795*m) + bits (0.3795*m) :=
      add_le_add le_rfl (bits_mono (by linarith))
    _ = bits (1+0.3795*m) := by rw [bits_add,bits_one]; ring
    _ ≤ _ := bits_mono (by linarith)

def gain : ℝ := 0.0401
def exponent : ℝ := gain / (21*22)

theorem exponent_value : exponent = 401 / 4620000 := by norm_num [exponent,gain]
theorem exponent_gt : (1:ℝ)/11550 < exponent := by rw [exponent_value]; norm_num

/-- One favorable option with the actual gain, expressed in bits. This form
also allows zero-price candidates in the comparison. -/
theorem choose_option {ι : Type*} [Fintype ι] [Nonempty ι] {m W l : ℝ}
    (hm : 10000 ≤ m) (hW : 0 < W) (value cost : ι → ℝ)
    (lower : W * bits (2*m*l+0.4197*m) ≤ ∑ i, value i)
    (upper : ∑ i, bits (cost i) ≤ bits (0.3795*m) + bits (0.378*m)) :
    ∃ i, W * bits (2*m*l+gain*m+cost i) ≤ value i := by
  have h : ∑ i, W * bits (2*m*l+gain*m+cost i) ≤ ∑ i, value i := by
    simp only [bits_add (2*m*l+gain*m), ← Finset.mul_sum]
    apply le_trans _ lower
    apply mul_le_mul_of_nonneg_left _ hW.le
    refine (mul_le_mul_of_nonneg_left (upper.trans (options_bound hm)) (bits_pos _).le).trans ?_
    rw [← bits_add]
    apply bits_mono
    unfold gain
    linarith
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,hi⟩

end BorderRank.Tripod
