import BorderRank.TrackingRates
import BorderRank.Tracking

/-! Summing the packet estimate over complete windows. The last window
is allowed to extend past the octave, with batch size one there. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Finset Tripod
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {α : ℝ}

theorem blocks_sum (f : ℕ → ℝ) {K : ℝ} {M W : ℕ} (pk : 0 ≤ K)
    (pw : 1 ≤ W) (w : W ≤ M) (pf : ∀ i, 0 ≤ f i)
    (h : ∀ J, M ≤ J → J ≤ 2*M → ∑ j ∈ Ico J (J+W), f j ≤ K*W) :
    ∑ j ∈ Ico M (2*M), f j ≤ 2*K*M := by
  have t (n : ℕ) (e : n ≤ M/W+1) : ∑ j ∈ Ico M (M+n*W), f j ≤ K*(n*W:ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le := (Nat.le_div_iff_mul_le pw).mp (show n ≤ M/W by omega)
      have a := h (M+n*W) (by omega) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc,← sum_Ico_consecutive f (by omega : M ≤ M+n*W)
        (by omega : M+n*W ≤ M+n*W+W),Nat.cast_add,mul_add]
      exact add_le_add (ih (by omega)) a
  have lo : M < (M/W+1)*W := (Nat.div_lt_iff_lt_mul pw).mp (Nat.lt_succ_self (M/W))
  have hi : (M/W+1)*W ≤ 2*M := by
    rw [Nat.add_one_mul];have := Nat.div_mul_le_self M W;omega
  have inc : Ico M (2*M) ⊆ Ico M (M+(M/W+1)*W) := by
    intro j hj
    simp only [mem_Ico] at hj ⊢
    omega
  apply (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => pf i)).trans
  apply (t _ le_rfl).trans
  have a : (↑((M/W+1)*W):ℝ) ≤ 2*M := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left a pk]

end BorderRank.Tracking
