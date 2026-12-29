import BorderRank.Asymptotic
import BorderRank.TripodRectMoment
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank
open _root_.OAI.LinearAlgebra.MatrixExponent
open Real Filter
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {a b c : ℕ}

open Tripod.Capped.Rect

private theorem sorted_price {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x) (q : z ≤ y) :
    Rectangle.benchmark x y z = price x y z := by
  have hx := hz.trans h
  have hy := hz.trans q
  rcases hz.eq_or_lt with e|p
  · subst z
    have e := mul_nonneg hx hy
    rw [Rectangle.benchmark,price,ite_eq_right (by simp [not_lt.mpr e]),
      max_eq_left (max_le (by linarith) (by linarith))]
    simp
  have px := p.trans_le h
  have py := p.trans_le q
  rw [Rectangle.benchmark,price_sorted px py p h q,mul_comm (x+y)]
  split
  · rw [max_eq_left (by linarith),Tripod.curve]
    field_simp
    ring
  rw [max_eq_right (by linarith)]
  simp

theorem U_eq_price {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Rectangle.U x z y = price x y z := by
  have rev : price x z y = price x y z := by
    have e : Tripod.curve x z y = Tripod.curve x y z := by unfold Tripod.curve; ring
    simp only [price,e,max_comm,max_left_comm,mul_comm,add_comm,and_assoc,and_comm]
  rw [← rev, Rectangle.U]
  split
  · rename_i h
    exact sorted_price hy (le_min_iff.mp h).1 (le_min_iff.mp h).2
  rename_i h
  split
  · rename_i p
    rw [sorted_price hx p (by rw [min_eq_left p] at h;exact le_of_not_ge h),price_turn x z y]
  rename_i p
  have e := le_of_not_ge p
  rw [sorted_price hz (by rw [min_eq_right e] at h;exact le_of_not_ge h) e,← price_turn y x z]

end BorderRank
