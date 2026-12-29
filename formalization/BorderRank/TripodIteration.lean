import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rounding and amplification argument in §3

A conversion of a copies into b copies is reapplied in whole batches.
The finite loss is bounded independently of the number of iterations.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace BorderRank.Tripod

open Real

/-- The copy counts that suffice when we demand b² final copies. -/
def copies (a b : ℕ) : ℕ → ℕ
  | 0 => b^2
  | k+1 => a * ⌈(copies a b k : ℝ) / b⌉₊

variable {a b : ℕ}

theorem copies_step (a : ℕ) (hb : 0 < b) (k : ℕ) :
    copies a b k ≤ b * ⌈(copies a b k : ℝ) / b⌉₊ := by
  have e := (div_le_iff₀ (show 0 < (b:ℝ) by exact_mod_cast hb)).mp
    (Nat.le_ceil ((copies a b k : ℝ) / b))
  rw [mul_comm]
  exact_mod_cast e

theorem copies_bounds (hb : 0 < b) (hab : b < a) (k : ℕ) :
    (b:ℝ)^2 * ((a:ℝ)/b)^k ≤ copies a b k ∧
    (copies a b k : ℝ) + 2 * b^2 ≤ 3 * b^2 * ((a:ℝ)/b)^k := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hab' : (b:ℝ) + 1 ≤ a := by exact_mod_cast hab
  have ha : 0 < (a:ℝ) := by linarith
  induction k with
  | zero =>
    simp only [copies, pow_zero, mul_one, Nat.cast_pow]
    constructor <;> linarith
  | succ k ih =>
    have low := Nat.le_ceil ((copies a b k : ℝ) / b)
    have hi := Nat.ceil_lt_add_one (show 0 ≤ (copies a b k : ℝ) / b by positivity)
    have e : (a:ℝ) + 2 * b^2 ≤ (a:ℝ) / b * (2 * b^2) := by
      rw [show (a:ℝ) / b * (2 * b^2) = 2 * a * b by field_simp]
      nlinarith only [hb1, hab', mul_nonneg (sub_nonneg.mpr hab')
        (show 0 ≤ 2 * (b:ℝ) - 1 by linarith)]
    simp only [copies, Nat.cast_mul, pow_succ _ k]
    have norm : (copies a b k : ℝ) * (a / (b:ℝ)) = a * ((copies a b k:ℝ) / b) := by ring
    constructor
    · linarith only [norm, mul_le_mul_of_nonneg_right ih.1 (div_pos ha hb').le,
        mul_le_mul_of_nonneg_left low ha.le]
    · linarith only [norm,e, mul_le_mul_of_nonneg_right ih.2 (div_pos ha hb').le,
        mul_lt_mul_of_pos_left hi ha]

theorem copies_le (hb : 0 < b) (hab : b < a) (k : ℕ) :
    (copies a b k : ℝ) ≤ 3 * b^2 * ((a:ℝ)/b)^k := by
  linarith only [(copies_bounds hb hab k).2, sq_nonneg (b:ℝ)]

theorem copies_pos (hb : 0 < b) (hab : b < a) (k : ℕ) :
    0 < copies a b k := by
  have ha := hb.trans hab
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) (copies_bounds hb hab k).1)

/-- A constant loss on every iterate yields a strict excess for one copy.
The chosen λ depends only on the exponent and the initial uniform constant. -/
theorem amplify {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ z η : ℝ, 0 ≤ z → 1 ≤ η →
      (∀ k : ℕ, 0 < k → C * (1 + k*z)^c ≤ η^k) →
      (1 + lam * z)^c ≤ η := by
  let y := (2/C) ^ c⁻¹
  have hy : 0 < y := by unfold y; positivity
  have eq : C * y^c = 2 := by
    unfold y
    rw [Real.rpow_inv_rpow (by positivity) hc.ne']
    field_simp
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := min (1/(2*y)) (Real.log 2/(4*y*c))
  have ht : 0 < t := by unfold t; exact lt_min (by positivity) (by positivity)
  refine ⟨t, ht, ?_⟩
  intro z η hz hη h
  rcases hz.eq_or_lt with hz | hz
  · simpa [← hz] using hη
  by_cases large : 2 * y ≤ z
  · have tc := (le_div_iff₀ (show 0 < 2*y by positivity)).mp
      (show t ≤ 1/(2*y) from min_le_left _ _)
    have comp : y * (1+t*z) ≤ 1+z := by
      linarith only [large,mul_le_mul_of_nonneg_right tc hz.le]
    have hx := h 1 (by decide)
    simp only [Nat.cast_one, one_mul, pow_one] at hx
    have u := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) comp hc.le) hC.le
    rw [Real.mul_rpow hy.le (by positivity), ← mul_assoc, eq] at u
    linarith only [u,hx,show 0 < (1+t*z)^c by positivity]
  let k := ⌈y/z⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have kmin : y ≤ (k:ℝ)*z := (div_le_iff₀ hz).mp (Nat.le_ceil _)
  have kmax : (k:ℝ)*z ≤ 4*y := by
    have u := (lt_div_iff₀ hz).mp
      (show (k:ℝ)-1 < y/z by
        linarith only [Nat.ceil_lt_add_one (show 0 ≤ y/z by positivity)])
    linarith only [u,large,hy]
  have ge : 2 ≤ η^k := by
    rw [← eq]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy.le (by linarith only [kmin]) hc.le) hC.le) (h k hk)
  have hp : 0 < η := by linarith
  have lx := Real.log_le_log (by norm_num) ge
  rw [Real.log_pow] at lx
  have ct := (le_div_iff₀ (show 0 < 4 * y * c by positivity)).mp
    (show t ≤ Real.log 2/(4*y*c) from min_le_right _ _)
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_rpow (by positivity)]
  apply le_of_mul_le_mul_left _ hk'
  have lp := Real.log_le_sub_one_of_pos (show 0 < 1 + t*z by positivity)
  linarith only [lx,ct, mul_le_mul_of_nonneg_right kmax (mul_pos ht hc).le,
    mul_le_mul_of_nonneg_left lp (mul_pos hk' hc).le]

end BorderRank.Tripod
