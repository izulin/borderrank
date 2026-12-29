import BorderRank.ExceptionalAxisMetric

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Axis
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {v : Pt}
  {x : Position} {μ : Steering.Law Position}


def row (i : Bool) : Triple := fun l =>
  if i then (if l=0 then 1 else 0) else if l=0 then 0 else if l=1 then 1 else -1

def denom (H : Arms) (i : Bool) := if i then p H else q H

def ideal (H : Arms) (h : ℝ) (l m : Fin 3) :=
  ((if l=m then 2*z H l else 0)-2*z H l*z H m)*h

theorem row_small (i : Bool) (l : Fin 3) : |row i l| ≤ 1 := by
  unfold row
  split_ifs <;> norm_num

theorem de_pos (H : Arms) (i : Bool) : 0 < denom H i := by
  cases i
  · exact q_pos H
  exact p_pos H

theorem row_eq (H : Arms) (x y : Position) (i : Bool) :
    dx i (atPoint H x) (atPoint H y) =
      dot (row i) (Rect.stepShape (z H) x y) / denom H i := by
  cases i
  · rw [dx_false]
    norm_num [row,dot,denom]
    ring
  · rw [dx_true]
    norm_num [row,dot,denom]

theorem row_mean (H : Arms) (v : Pt) (h : ℝ) (i : Bool) :
    2*h*dot (row i) (move H v) = h*X i v * denom H i := by
  cases i <;> norm_num [row,dot,move,denom,X] <;> ring

theorem row_mix (i j : Bool) (v : Triple) :
    dot (row i) v * dot (row j) v =
      ∑ l, ∑ m, row i l * row j m * (v l*v m) := by
  simp only [dot,Fin.sum_univ_three]
  ring

variable (w : Window k a R c U H (1,γ) t)
include w

theorem de_low (i : Bool) : c ≤ denom H i := by
  cases i
  · exact q_low w
  exact p_low w

theorem row_cross (h : ℝ) (i j : Bool) :
    (∑ l, ∑ m, row i l * row j m * ideal H h l m) =
      (if i=j then h else 0)*(denom H i * denom H j) := by
  cases i <;> cases j <;> norm_num [row,ideal,Fin.sum_univ_three,denom,iso w]
  · rw [← sq,q_sq];ring
  · rw [← sq,p_sq];ring

theorem cross_value (est : Rect.Estimates (z H) (Rect.phaseK c) (span k) (eps k)
    (move H v) x μ) (i j : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x) (atPoint H y))-
      (if i=j then span k else 0)| ≤
      9*Rect.phaseK c/c^2*(√(span k)+span k^2*‖v‖+span k^2*eps k) := by
  let S := Rect.stepShape (z H) x
  let K := Rect.phaseK c
  let E := √(span k)+span k^2*‖v‖+span k^2*eps k
  have hp := w.patch.pos
  have he := eps_pos k
  have hE : 0 ≤ E := by unfold E;positivity
  have hK : 0 ≤ K := by unfold K Rect.phaseK;positivity
  have hD := mul_pos (de_pos H i) (de_pos H j)
  let err (l m : Fin 3) := μ.expect (fun y => S y l * S y m) - ideal H (span k) l m
  have term (l m : Fin 3) : |row i l * row j m * err l m| ≤ K*E := by
    rw [abs_mul]
    have hc : |row i l * row j m| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (row_small i l)).trans (row_small j m)
    apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans
    apply (est.cross l m).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (move_le H v) (sq_nonneg _))) le_rfl) hK
  have bound : |∑ l, ∑ m, row i l * row j m * err l m| ≤ 9*K*E := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _ : Fin 3, ∑ _ : Fin 3, K*E)
    · exact sum_le_sum (fun l _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun m _ => term l m)))
    simp only [Fin.sum_univ_three];exact le_of_eq (by ring)
  have e (y : Position) :
      dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x) (atPoint H y) =
        (∑ l, ∑ m, row i l * row j m * (S y l*S y m)) / (denom H i * denom H j) := by
    rw [row_eq,row_eq,div_mul_div_comm,row_mix]
  simp only [e,Steering.Law.expect_div,Steering.Law.expect_sum,Steering.Law.expect_mul]
  rw [div_sub' hD.ne',mul_comm (denom H i * denom H j) (if i=j then span k else 0),← row_cross w,abs_div,abs_of_pos hD]
  simp only [← sum_sub_distrib,← mul_sub]
  apply (div_le_div_of_nonneg_right bound hD.le).trans
  rw [div_mul_eq_mul_div]
  have ge : c^2 ≤ denom H i * denom H j := by
    rw [sq]
    exact mul_le_mul (de_low w i) (de_low w j) hp.le (de_pos H _).le
  have pos : 0 ≤ 9*K*E := mul_nonneg (mul_nonneg (by norm_num) hK) hE
  exact div_le_div_of_nonneg_left pos (pow_pos hp 2) ge

end Axis
end BorderRank.Exceptional.Line
