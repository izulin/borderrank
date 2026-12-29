import BorderRank.ExceptionalCharges

/-! # The total excess of the horizontal cost is bounded by the initial mass -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Line.Roster
open Real Finset Stop Gauss
variable {k i j l : ℕ} (r : Roster k)

theorem home (l : ℕ) : (r.board 0).τ l = r.T l := by
  change r.T l-tick k 0 = _
  simp

theorem trace_one (j : ℕ) (hl : l ∈ (r.board j).S) :
    norming^2*G2 true (delay k 0 j+(r.board j).τ l) (r.m l) 0 -
      norming^2*G2 false (delay k 0 j+(r.board j).τ l) (r.m l) 0 ≤
      2*r.kernel 0 l 0/r.T l := by
  rw [r.rolled]
  have h := r.list j hl
  have b := r.kernel_pos 0 (l:=l) (by rw [r.initial];exact h) 0
  have p := (smooth_pos k).trans_le (r.away _ h)
  have q := add_pos (smooth_pos k) p
  have hd : drift true (smooth k+r.T l) (r.m l) 0 ^ 2 -
      drift false (smooth k+r.T l) (r.m l) 0 ^ 2 ≤ 2/r.T l := by
    simp only [drift,dx,X,ite_true,Bool.false_eq_true,ite_false,Prod.fst_zero,Prod.snd_zero,
      r.axis _ h,sub_zero,zero_div,neg_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,neg_neg]
    rw [div_pow,div_le_div_iff₀ (by positivity) p]
    have e := pow_le_pow_left₀ p.le (le_add_of_nonneg_left (smooth_pos k).le :
      r.T l ≤ smooth k+r.T l) 2
    linarith only [e,mul_le_mul_of_nonneg_right (r.near _ h) p.le]
  unfold kernel at b ⊢
  rw [r.home] at b ⊢
  unfold G2
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [mul_le_mul_of_nonneg_right hd b.le]

theorem trace_now (j : ℕ) :
    span k*(H (delay k 0 j) 0 ((r.board j).fish 0 true) -
      H (delay k 0 j) 0 ((r.board j).fish 0 false)) ≤
    ∑ l ∈ (r.board 0).S, r.eligible j l*(2*r.kernel 0 l 0/r.T l) := by
  have p := delay_pos (Nat.zero_le j) k
  have d := (r.board j).discount p le_rfl (p:=0) rfl
  apply (mul_le_mul_of_nonneg_left d (span_pos _).le).trans
  rw [add_zero,Mix.curve,Mix.curve,← sum_sub_distrib,mul_sum,r.filter (Nat.zero_le j)]
  apply sum_le_sum
  intro l _
  unfold eligible
  split
  next h => exact mul_le_mul_of_nonneg_left (r.trace_one j h) (span_pos k).le
  rw [zero_mul]

theorem trace :
    (∑ j ∈ Ico 0 (rounds k), span k*H (delay k 0 j) 0 ((r.board j).fish 0 true)) -
    (∑ j ∈ Ico 0 (rounds k), span k*H (delay k 0 j) 0 ((r.board j).fish 0 false)) ≤
      2*r.total 0 0 := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (sum_le_sum (s:=Ico 0 (rounds k)) fun j _ => r.trace_now j).trans
  rw [sum_comm,total_eq,mul_add,mul_sum]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by norm_num) (floor_pos _).le))
  apply sum_le_sum
  intro l hl
  rw [← sum_mul]
  have p := r.kernel_pos 0 hl 0
  have h := r.list 0 hl
  have q := (smooth_pos k).trans_le (r.away _ h)
  apply (mul_le_mul_of_nonneg_right (r.lifetime h) (by positivity :
    0 ≤ 2*r.kernel 0 l 0/r.T l)).trans
  rw [mul_div_cancel₀ _ q.ne']

end BorderRank.Exceptional.Line.Roster
