import BorderRank.DensityCrop
import BorderRank.Separation

/-! Batching and normalization of actual geometric border ranks. -/
namespace BorderRank
noncomputable section
open Density Real Tripod Finset Filter
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 900000

def rate : ℝ := 9/4 * log 2
theorem rate_pos : 0 < rate :=
  mul_pos (by norm_num) (log_pos (by norm_num))

theorem price_dyadic (j : ℕ) :
    ((2^j : ℕ):ℝ)^(9/4:ℝ) = exp (rate*j) := by
  push_cast
  rw [Real.rpow_def_of_pos (by positivity), log_pow]
  unfold rate
  ring_nf

variable (K : Type u) [Field K]

def cost (j r : ℕ) := br (batch r (square K (2^j)))
def overhead (j r : ℕ) := cost K j r / ((r:ℝ) * exp (rate*j))

theorem cost_one (j : ℕ) : cost K j 1 = br (square K (2^j)) := br_one _

theorem dyadic (j : ℕ) :
    (br (square K (2^j)) : ℝ) = exp (rate*j) * overhead K j 1 := by
  rw [overhead, cost_one, Nat.cast_one, one_mul]
  field_simp

theorem sub_cost (a i j r : ℕ) (hr : 1 ≤ r) :
    cost K (j+i) a ≤ ⌈((a:ℝ) * cost K i 1) / r⌉₊ * cost K j r := by
  let m := ⌈((a:ℝ) * cost K i 1) / r⌉₊
  have h : (a:ℝ) * cost K i 1 ≤ (m:ℝ)*r :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h' : a * cost K i 1 ≤ m*r := by exact_mod_cast h
  rw [cost_one] at h'
  unfold cost
  rw [pow_add]
  exact mm_group K _ _ _ _ _ _ _ _ m h'

theorem normalized_substitution {a : ℕ} (ha : 1 ≤ a) :
    BatchCost rate a (overhead K) :=
  normalize_cost (R := cost K) ha fun i j r _ _ hr => sub_cost K a i j r hr

theorem overhead_le (j r : ℕ) (hr : 1 ≤ r) : overhead K j r ≤ overhead K j 1 := by
  have h : (cost K j r:ℝ) ≤ (r:ℝ) * cost K j 1 := by
    rw [cost_one]
    exact_mod_cast br_batch (square K (2^j)) r
  unfold overhead
  rw [Nat.cast_one,one_mul]
  apply le_trans (div_le_div_of_nonneg_right h (by positivity))
  apply le_of_eq
  field_simp

variable {K}

theorem Contact.overhead_ge (s : Contact K symmetric) (j r : ℕ) (hr : 1 ≤ r) :
    1 ≤ overhead K j r := by
  apply (one_le_div (by positivity : 0 < (r:ℝ) * exp (rate*j))).mpr
  rw [← price_dyadic]
  exact s.total (by positivity)

theorem Contact.dyadic_density (s : Contact K symmetric) {B C : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ i : ℕ, 1 ≤ i → overhead K i 1 ≤ B * Real.sqrt i)
    (hm : ∀ J M : ℕ, 1 ≤ J →
      ∑ n ∈ Ico J (J+M), 1 / overhead K n 1 ^ 2 ≤ C * Real.log (1 + M)) :
    ∃ L : ℝ, 0 < L ∧ ∀ T : ℕ, 1 ≤ T →
    9 * T ≤ 10 * ((Icc 1 T).filter fun k =>
      9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good (overhead K) j L).card).card :=
  square_density rate_pos hC hB (fun j r _ hr => s.overhead_ge j r hr) hu hm
    (normalized_substitution K le_rfl)

theorem dyadic_lower {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K : Type u} [Field K] (s : Contact K symmetric),
      s.system.ShiftRuns symmetric → s.system.Labels symmetric.A C →
      ∀ j : ℕ, (j:ℝ)^exponent ≤ A*overhead K j 1 := by
  obtain ⟨l,hl,h⟩ := square_batch.{u} hc
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨((l*log 2)^exponent)⁻¹,by positivity,?_⟩
  intro K _ s runs labels j
  have hs := h s runs labels (2^j) 1 (by positivity) (by decide)
  rw [price_dyadic,br_one,dyadic,Nat.cast_one,log_one,add_zero,one_mul,div_one] at hs
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hs
  have u := (mul_le_mul_iff_right₀ (exp_pos _)).mp hs
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity),mul_comm,← Real.mul_rpow (by positivity) (by positivity)]
  apply le_trans _ u
  exact Real.rpow_le_rpow (by positivity) (by linarith) exp_pos_tripod.le

end
end BorderRank
