import BorderRank.ExceptionalFar

/-! Aggregating the Gaussian tails over the active list. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

variable {I : Type} {u : Mix I}

theorem Active.far_sum (a : Active k u) (x : Pt) :
    ∑ i ∈ u.S, norming^2*(exp (-(1000*poly k))*G (2*(u.τ i+smooth k)) (u.m i) x) ≤
      u.raw (smooth k) x * exp (-(500*poly k)) := by
  have p := smooth_pos k
  have l : exp (-(20*poly k)) ≤ u.raw (smooth k) x :=
    a.base.symm.le.trans (u.floor p.le x)
  apply le_trans (b:=∑ _ ∈ u.S,exp (-(1000*poly k)))
  · apply sum_le_sum
    intro i hi
    have h : 1 ≤ 2*(u.τ i+smooth k) := by linarith [a.time i hi,smooth_one k]
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (exp_pos _).le ((broad_peak (zero_lt_one.trans_le h) _ _).trans
      (div_le_self zero_le_one h))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (a.size.trans (exp_scale _ _)) (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right l (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith only [poly_pos k]

theorem eps_exp (h : Large k) : eps k ≤ exp (-(30*poly k)) := by
  have lg : 2/3 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have v := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) (by decide : 0 < 6)
    norm_num [sum_range_succ,Nat.factorial] at v
    linarith
  have a : exp (30*poly k) ≤ M k^49 := by
    rw [← log_le_log_iff (exp_pos _) (pow_pos (M_pos _) _),log_exp,M,log_pow,log_pow,
      Nat.cast_ofNat]
    have z := h.big
    unfold poly at z ⊢
    linarith only [z,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) k)]
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left a (eps_pos _).le).trans h.eps_high

end BorderRank.Exceptional.Line
