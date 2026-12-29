import BorderRank.HeatScale
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
namespace Scale
variable {s : Scale} {t v x y z : ℝ} {i j : ℤ}

theorem exp3 (h : |x| ≤ 1) : |exp x - (1+x+x^2/2)| ≤ |x|^3 := by
  have a := Real.exp_bound h (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at a
  linarith [show 0 ≤ |x|^3 by positivity]

theorem log2 (h : |x| ≤ 1/4) :
    |log (1+x) - x| ≤ 4*|x|^2 ∧ |log (1+x)| ≤ 2*|x| := by
  have p : 0 < 1+x := by linarith [abs_le.mp h]
  have a := log_le_sub_one_of_pos p
  have b := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at b
  have v : -log (1+x) ≤ (1+x)⁻¹ - 1 := by linarith
  rw [le_sub_iff_add_le,← one_div,le_div_iff₀ p] at v
  have l : |log (1+x)| ≤ 2*|x| := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ p
      linarith only [v,neg_le_abs x,mul_le_mul_of_nonneg_left
        (show (1:ℝ)/2 ≤ 1+x by linarith [abs_le.mp h]) (abs_nonneg x)]
    linarith [le_abs_self x,abs_nonneg x]
  have b' := Real.abs_exp_sub_one_sub_id_le
    (show |log (1+x)| ≤ 1 by linarith)
  rw [exp_log p,add_sub_cancel_left,abs_sub_comm] at b'
  refine ⟨b'.trans ?_,l⟩
  linarith only [sq_abs (log (1+x)),pow_le_pow_left₀ (abs_nonneg _) l 2]

theorem log3 (h : |x| ≤ 1/4) : |log (1+x) - (x-x^2/2)| ≤ 20*|x|^3 := by
  obtain ⟨b,c⟩ := log2 h
  set y := log (1+x)
  have p : 0 < 1+x := by linarith [abs_le.mp h]
  have e := exp3 (show |y| ≤ 1 by linarith)
  rw [show exp y = 1+x from exp_log p] at e
  have t : |y^2-x^2| ≤ 4*|x|^2*(|y|+|x|) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul b (abs_add_le _ _) (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp t,pow_le_pow_left₀ (abs_nonneg _) c 3,
    mul_le_mul_of_nonneg_left c (sq_nonneg |x|),show 0 ≤ |x|^3 by positivity]

theorem Otrivial (s : Scale) (x : ℝ) (hx : 0 ≤ x) : s.B x 0 x := B.self hx

theorem B.abs3 (u : s.B v i x) (a : s.O j x) : s.B v (i+j+j) (|x|^3) := by
  convert (u.right a).right a |>.dom (y:=|x|^3) ?_ using 1
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |x|^3)]
  exact le_of_eq (by ring)

theorem B.exp (u : s.B v 4000 x) (w : s.O (-6290) v) :
    s.B v (-500) (Real.exp x - (1+x+x^2/2)) := by
  have a := u.erase w
  exact ((u.abs3 a).up (j:=-500)).dom ((exp3 (by linarith [a.short])).trans
    (le_abs_self _))

theorem B.log (u : s.B v 4000 x) (w : s.O (-6290) v) :
    s.B v (-500) (Real.log (1+x) - (x-x^2/2)) := by
  have a := u.erase w
  exact (((B.scalar 20).left (u.abs3 a)).up (j:=-500)).dom
    ((log3 (by linarith [a.short])).trans (le_abs_self _))

theorem B.logLinear (u : s.B v 800 x) (w : s.O (-6290) v) :
    s.B v (-500) (Real.log (1+x)-x) := by
  have a := u.erase w
  have t : s.B v (1+(800+(800+ -6290))) (4*|x|^2) := by
    rw [sq_abs,pow_two]
    exact (B.scalar 4).left (u.right a)
  exact (t.up (j:=-500)).dom ((log2 (by linarith [a.short])).1.trans (le_abs_self _))
end Scale
end BorderRank.Tripod.Capped.Heat
