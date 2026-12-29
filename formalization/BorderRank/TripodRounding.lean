import BorderRank.Tripod

/-! Repeating the common input count and rounding each independent
batch conversion to a whole number of groups loses at most one group
of each kind. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Finset
variable {n R a : ℕ} {b m r : Fin n → ℕ} {y : ℝ}

theorem groups_before {k m b r : ℕ} (pr : 0 < r) :
    (k:ℝ)*(m*b/(r:ℝ)) ≤ ↑((k*m/r)*b) + (b:ℝ) := by
  have p : (0:ℝ) < r := by exact_mod_cast pr
  have le : k*m ≤ (k*m/r+1)*r :=
    (Nat.div_lt_iff_lt_mul pr).mp (Nat.lt_succ_self _ ) |>.le
  have eq : (k:ℝ)*m ≤ (↑(k*m/r)+1:ℝ)*r := by exact_mod_cast le
  rw [Nat.cast_mul,← mul_div_assoc,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg b)]

theorem rounded_groups (py : 0 < y) (cap : y ≤ 1) (pR : 0 < R)
    (pr : ∀ i,0 < r i) (bound : ∑ i,b i ≤ R)
    (value : y ≤ ∑ i,(m i:ℝ)*b i / r i) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ)*y ≤ 3*R ∧ R ≤ ∑ i, (k*m i/r i)*b i := by
  let k := ⌈2*R/y⌉₊
  have pk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have le : 2*(R:ℝ) ≤ k*y := (div_le_iff₀ py).mp (Nat.le_ceil _)
  have up : (k:ℝ)*y ≤ 3*R := by
    have r1 : 1 ≤ (R:ℝ) := by exact_mod_cast pR
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*R/y by positivity)
    have t := mul_le_mul_of_nonneg_right h.le py.le
    rw [add_mul,div_mul_cancel₀ _ py.ne'] at t
    unfold k
    linarith only [t,cap,r1]
  refine ⟨k,pk,up,?_⟩
  have z := le.trans (mul_le_mul_of_nonneg_left value (Nat.cast_nonneg k))
  rw [mul_sum] at z
  have h := z.trans (sum_le_sum fun i _ => groups_before (pr i))
  rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at h
  have bound' : (↑(∑ i,b i):ℝ) ≤ R := by exact_mod_cast bound
  apply Nat.cast_le (α:=ℝ) |>.mp
  linarith only [h,bound']

end BorderRank.Tripod.Sharing
