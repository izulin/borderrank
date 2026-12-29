import BorderRank.ExceptionalSpeed

/-! # Two finite harmonic sums for the centered and the shifted clocks -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss
variable {k i j n : ℕ} {s t h : ℝ}

theorem temporal_le (g : Large k) (hj : j ≤ rounds k) :
    tick k j ≤ M k/16 := (tick_mono hj k).trans g.rounds_small

theorem delay_upper (g : Large k) (hj : j ≤ rounds k) (i : ℕ) :
    delay k i j ≤ M k := by
  have e : 2*smooth k ≤ M k :=
    (pmul g.big (by norm_num) (by decide : 6400 < 8000)).trans g.top
  rw [delay]
  linarith only [e,temporal_le g hj,tick_pos k i,M_pos k]

theorem log_gap (ht : 0 < t) (hs : 0 < s) : (s-t)/s ≤ log s-log t := by
  have e := one_sub_inv_le_log_of_pos (div_pos hs ht)
  rw [log_div hs.ne' ht.ne',inv_div] at e
  rwa [sub_div,div_self hs.ne']

theorem sum_delay (g : Large k) (hi : i ≤ rounds k) :
    ∑ j ∈ Ico i (rounds k), span k / delay k i j ≤ 2*poly k := by
  let v j := log (delay k i j)
  have h (j) (hj : j ∈ Ico i (rounds k)) :
      span k/delay k i j ≤ 2*(v (j+1)-v j) := by
    have p := delay_pos (mem_Ico.mp hj).1 k
    have hs := span_pos k
    have q := log_gap p (add_pos p hs)
    rw [add_sub_cancel_left] at q
    have hh : span k ≤ delay k i j := by
      linarith only [delay_le (mem_Ico.mp hj).1 k,factor g,hs]
    unfold v
    rw [delay_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2))
    field_simp
    linarith only [hh]
  apply (sum_le_sum h).trans
  rw [← mul_sum,sum_Ico_sub v hi]
  have lo : 0 ≤ v i := log_nonneg (by rw [delay_self]; exact smooth_one _)
  have up := (log_le_log (delay_pos hi k) (delay_upper g le_rfl i)).trans (log_main k)
  unfold v at lo ⊢
  linarith only [lo,up]

namespace Roster
variable (r : Roster k) {l : ℕ}

theorem time_hi (hl : l ∈ (r.board i).S) :
    (r.board i).τ l ≤ M k :=
  (sub_le_self _ (tick_pos _ _)).trans ((r.upper _ (r.list _ hl)).trans (all_time r.toLarge))

theorem time_one (hl : l ∈ (r.board i).S) :
    1 ≤ (r.board i).τ l := (smooth_one k).trans ((r.active i).time _ hl)

def cost (l j : ℕ) := if l ∈ (r.board j).S then span k/(r.board j).τ l else 0

theorem cost_nonneg (l j : ℕ) : 0 ≤ r.cost l j := by
  unfold cost
  split
  next h => exact (div_pos (span_pos k) ((r.board j).time _ h)).le
  exact le_rfl

theorem one_fee (j l : ℕ) :
    r.cost l j ≤ log (max 1 ((r.board j).τ l))-log (max 1 ((r.board (j+1)).τ l)) := by
  rw [cost,r.shift_one]
  split
  next h =>
    have p := (r.board j).time _ h
    have q : 1 ≤ (r.board j).τ l-span k := by
      linarith only [factor r.toLarge,(r.active j).time _ h,span_one k]
    rw [max_eq_right q,max_eq_right (r.time_one h)]
    simpa using log_gap (zero_lt_one.trans_le q) p
  exact sub_nonneg.mpr (log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..))
    (max_le_max le_rfl (sub_le_self _ (span_pos _).le)))

theorem harmonic (hi : i ≤ rounds k) (hl : l ∈ (r.board i).S) :
    ∑ j ∈ Ico i (rounds k), r.cost l j ≤ log ((r.board i).τ l) := by
  let v j := -log (max 1 ((r.board j).τ l))
  have h (j) (_ : j ∈ Ico i (rounds k)) : r.cost l j ≤ v (j+1)-v j := by
    unfold v
    linarith only [r.one_fee j l]
  apply (sum_le_sum h).trans
  rw [sum_Ico_sub v hi]
  unfold v
  rw [max_eq_right (r.time_one hl)]
  linarith only [log_nonneg (le_max_left (1:ℝ) ((r.board (rounds k)).τ l))]

theorem plain (hi : i ≤ rounds k) (hl : l ∈ (r.board i).S) :
    ∑ j ∈ Ico i (rounds k), r.cost l j ≤ poly k :=
  (r.harmonic hi hl).trans ((log_le_log ((r.board i).time _ hl)
    (r.time_hi hl)).trans (log_main _))

theorem product (hi : i ≤ rounds k) (hl : l ∈ (r.board i).S) :
    ∑ j ∈ Ico i (rounds k), r.cost l j/delay k i j ≤ 3*poly k/(r.board i).τ l := by
  have h (j) (hj : j ∈ Ico i (rounds k)) :
      r.cost l j/delay k i j * (r.board i).τ l ≤
        r.cost l j + span k/delay k i j := by
    have d := delay_pos (mem_Ico.mp hj).1 k
    have p := span_pos k
    unfold cost
    split
    next h =>
      have u := (r.board j).time _ h
      have v : (r.board i).τ l ≤ delay k i j+(r.board j).τ l := by
        rw [r.rolled]; exact le_add_of_nonneg_left (smooth_pos _).le
      field_simp
      linarith only [v]
    simp [(div_pos p d).le]
  rw [le_div_iff₀ ((r.board i).time _ hl),sum_mul]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib]
  linarith only [r.plain hi hl,sum_delay r.toLarge hi]

end Roster
end BorderRank.Exceptional.Line
