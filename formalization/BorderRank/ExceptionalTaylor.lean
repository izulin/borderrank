import BorderRank.ExceptionalCalendar

/-! The normalized Gaussian derivatives for a backward phase.
The quadratic term includes the deterministic change of time. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

def Close (k : ℕ) (s : ℝ) (m x : Pt) :=
  dx true m x ^ 2 + dx false m x ^ 2 ≤ poly k^2*s
def Hess (i j : Bool) (s : ℝ) (m x : Pt) :=
  drift i s m x * drift j s m x - if i=j then 1/s else 0
def linear (s : ℝ) (m x y : Pt) := ∑ i : Bool, drift i s m x * dx i x y
def quadratic (k : ℕ) (s : ℝ) (m x y : Pt) :=
  (∑ i : Bool, ∑ j : Bool, Hess i j s m x * (dx i x y*dx j x y - if i=j then span k else 0))/2

theorem positive (hs : smooth k ≤ s) : 0 < s := zero_lt_one.trans_le ((smooth_one _).trans hs)

theorem slope_le (hs : smooth k ≤ s) (c : Close k s m x) (i : Bool) :
    |drift i s m x| ≤ poly k/√s := by
  have p := positive hs
  have q := poly_pos k
  have e : |dx i m x| ≤ poly k * √s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt p.le]
    unfold Close at c
    cases i <;>linarith only [c,sq_nonneg (dx true m x),sq_nonneg (dx false m x)]
  rw [Gauss.drift,abs_div,abs_neg,abs_of_pos p]
  exact (div_le_div_of_nonneg_right e p.le).trans_eq (by
    rw [div_eq_div_iff p.ne' (sqrt_pos.mpr p).ne',mul_assoc,← sq,sq_sqrt p.le])

theorem Hess_le (hs : smooth k ≤ s) (c : Close k s m x) (i j : Bool) :
    |Hess i j s m x| ≤ 2*poly k^2/s := by
  have p := positive hs
  have h := mul_le_mul (slope_le hs c i) (slope_le hs c j) (abs_nonneg _)
    (by have := poly_pos k; positivity)
  rw [← sq,div_pow,sq_sqrt p.le] at h
  unfold Hess
  apply (abs_sub _ _).trans
  rw [abs_mul]
  split
  · rw [abs_of_pos (by positivity : 0 < 1/s)]
    rw [mul_div_assoc]
    linarith only [h,div_le_div_of_nonneg_right (one_le_pow₀ (n:=2) (poly_ge k)) p.le]
  · rw [abs_zero,add_zero]
    exact h.trans (div_le_div_of_nonneg_right (by linarith [sq_nonneg (poly k)]) p.le)

theorem change_coord (l : ‖y-x‖ ≤ poly k*span k) (i : Bool) :
    |dx i x y| ≤ poly k*span k := by
  rw [Prod.norm_def] at l
  cases i
  · exact (le_max_right _ _).trans l
  exact (le_max_left _ _).trans l

end BorderRank.Exceptional.Line
