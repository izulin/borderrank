import BorderRank.ExceptionalHarmonic

/-! # Exchanging sums over phases and active centers -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Line.Roster
open Real Finset Stop Gauss
variable {k i j l : ℕ} (r : Roster k)

theorem filter (h : i ≤ j) (a : ℕ → ℝ) :
    ∑ l ∈ (r.board j).S, a l =
      ∑ l ∈ (r.board i).S, if l ∈ (r.board j).S then a l else 0 := by
  rw [← sum_filter]
  congr 1
  ext l
  rw [mem_filter]
  exact (and_iff_right_of_imp (fun h' => r.nested h h')).symm

theorem rate_cost (h : i ≤ j) (x : Pt) :
    span k * (r.board j).rate (delay k i j) x =
      ∑ l ∈ (r.board i).S, r.kernel i l x * r.cost l j := by
  rw [Mix.rate,mul_sum,r.filter h]
  apply sum_congr rfl
  intro l _
  rw [cost,r.rolled]
  split
  · change span k*(norming^2/_*G _ (r.m l) _) = _
    unfold kernel
    ring
  rw [mul_zero]

theorem charge (_hi : i ≤ rounds k) (x : Pt) {W : ℝ}
    (hw : 0 ≤ W)
    (h : ∀ l ∈ (r.board i).S, ∑ j ∈ Ico i (rounds k), r.cost l j ≤ W) :
    ∑ j ∈ Ico i (rounds k), span k*(r.board j).rate (delay k i j) x ≤ W*r.total i x := by
  have e := sum_congr (s₁:=Ico i (rounds k)) rfl
    (fun j hj => r.rate_cost (mem_Ico.mp hj).1 x)
  rw [e,sum_comm,r.total_eq,mul_add,mul_sum]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hw (floor_pos _).le))
  apply sum_le_sum
  intro l hl
  rw [← mul_sum,mul_comm W]
  exact mul_le_mul_of_nonneg_left (h _ hl) (r.kernel_pos _ hl _).le

theorem plain_bill (hi : i ≤ rounds k) (x : Pt) :
    ∑ j ∈ Ico i (rounds k), span k*(r.board j).rate (delay k i j) x ≤
      poly k*r.total i x :=
  r.charge hi x (poly_pos _).le (fun _ hl => r.plain hi hl)

theorem weighted_bill (hi : i ≤ rounds k) (x : Pt) :
    ∑ j ∈ Ico i (rounds k), span k*(r.board j).rate (delay k i j) x/delay k i j ≤
      3*poly k*r.fee i x := by
  have e (j) (hj : j ∈ Ico i (rounds k)) :
      span k*(r.board j).rate (delay k i j) x/delay k i j =
        ∑ l ∈ (r.board i).S, r.kernel i l x * (r.cost l j/delay k i j) := by
    rw [r.rate_cost (mem_Ico.mp hj).1,sum_div]
    simp only [mul_div_assoc]
  rw [sum_congr rfl e,sum_comm,r.fee_eq,mul_sum]
  apply sum_le_sum
  intro l hl
  rw [← mul_sum,← mul_div_assoc,mul_comm (3*poly k),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (r.product hi hl) (r.kernel_pos _ hl _).le

theorem vertical (p : Pt) (hp : p.2 = 0) :
    ∑ j ∈ Ico 0 (rounds k), span k*H (delay k 0 j) p ((r.board j).fish 0 false) ≤
      (3*log (poly k)+2*log (radius k))*r.total 0 p := by
  apply le_trans _ (r.charge (Nat.zero_le _) p
    (show 0 ≤ 3*log (poly k)+2*log (radius k) by
      have a := log_nonneg (poly_ge k)
      have b := log_nonneg r.toLarge.radius_one
      positivity) ?_)
  · exact sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((r.board j).J_vertical (delay_pos (Nat.zero_le _) k) p hp)
        (span_pos _).le
  intro l hl
  apply (r.harmonic (Nat.zero_le _) hl).trans
  have hi := r.upper l (r.list _ hl)
  have h := log_le_log ((r.board 0).time _ hl) (show (r.board 0).τ l ≤ poly k^3*radius k^2
    from (sub_le_self _ (tick_pos _ _)).trans hi)
  have p := poly_pos k
  have d := radius_pos k
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat,
    Nat.cast_ofNat] at h

def eligible (j l : ℕ) := if l ∈ (r.board j).S then span k else 0

theorem lifetime (hl : l ∈ r.S) :
    ∑ j ∈ Ico 0 (rounds k), r.eligible j l ≤ r.T l := by
  let f j := -max 0 ((r.board j).τ l)
  have one (j) (_ : j ∈ Ico 0 (rounds k)) : r.eligible j l ≤ f (j+1)-f j := by
    unfold eligible f
    rw [r.shift_one]
    split
    next h =>
      have p : 0 ≤ (r.board j).τ l-span k := by
        linarith only [(r.active _).time _ h,factor r.toLarge,span_pos k]
      rw [max_eq_right p,max_eq_right ((r.board j).time _ h).le]
      linarith only
    linarith only [max_le_max (le_refl (0:ℝ))
      (sub_le_self ((r.board j).τ l) (span_pos k).le)]
  apply (sum_le_sum one).trans
  rw [sum_Ico_sub f (Nat.zero_le _)]
  have e : (r.board 0).τ l = r.T l := by change r.T l - tick k 0 = _; simp
  unfold f
  rw [e,max_eq_right ((smooth_pos _).le.trans (r.away l hl))]
  linarith only [le_max_left (0:ℝ) ((r.board (rounds k)).τ l)]

end BorderRank.Exceptional.Line.Roster
