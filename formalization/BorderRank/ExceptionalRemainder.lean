import BorderRank.ExceptionalRadial
import BorderRank.HeatTaylor

/-! Cubic error for one normalized backward Gaussian step. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

theorem remainder {v L Q z : ℝ} (pv : 0 ≤ v) (hv : v ≤ 1/10)
    (hl : |L| ≤ v) (hq : |Q| ≤ v^2) (pz : 0 ≤ z) (hz : z ≤ v^2) :
    |exp ((L+Q)/(1-z))/(1-z) - (1+L+(Q+z+L^2/2))| ≤ 100*v^3 := by
  let A := (L+Q)/(1-z)
  have m : v^2 ≤ v/10 := by linarith only [mul_le_mul_of_nonneg_right hv pv]
  have p : 0 < 1-z := by linarith
  have t : |A| ≤ 2*v := by
    rw [show A=(L+Q)/(1-z) from rfl,abs_div,abs_of_pos p,div_le_iff₀ p]
    apply (abs_add_le _ _).trans
    linarith only [hl,hq,pv,m,mul_le_mul_of_nonneg_right (show z ≤ 1/10 by linarith) pv]
  have e : A - L - Q = A*z := by
    have u : A * (1-z) = L+Q := div_mul_cancel₀ _ p.ne'
    linarith only [u]
  have b : |A-L-Q| ≤ 2*v^3 := by
    rw [e,abs_mul,abs_of_nonneg pz]
    exact (mul_le_mul t hz pz (by positivity)).trans_eq (by ring)
  have c : |A-L| ≤ 2*v^2 := by
    rw [← sub_add_cancel (A-L) Q]
    apply (abs_add_le _ _).trans
    linarith only [b,hq,mul_le_mul_of_nonneg_right hv (sq_nonneg v),sq_nonneg v]
  have d : |A^2-L^2| ≤ 6*v^3 := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    have y := (abs_add_le A L).trans (add_le_add t hl)
    exact (mul_le_mul c y (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have k : |z*(L+Q+z+L^2/2)| ≤ 2*v^3 := by
    have y : |L+Q+z+L^2/2| ≤ 2*v := by
      rw [abs_le]
      have j := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs] at j
      constructor <;>linarith only [abs_le.mp hl,abs_le.mp hq,m,j,hz,pz,sq_nonneg L,pv]
    rw [abs_mul,abs_of_nonneg pz]
    exact (mul_le_mul hz y (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have j := Tripod.Capped.Heat.Scale.exp3 (x:=A) (by linarith only [t,hv])
  have w := j.trans (pow_le_pow_left₀ (abs_nonneg _) t 3)
  apply le_of_mul_le_mul_right _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne']
  change |exp A - _| ≤ _
  rw [abs_le]
  have r := mul_le_mul_of_nonneg_right (show z ≤ 1/10 by linarith) (show 0 ≤ v^3 by positivity)
  constructor <;>linarith only [abs_le.mp w,abs_le.mp d,abs_le.mp k,abs_le.mp b,
    r,show 0 ≤ v^3 by positivity]

def unitStep (k : ℕ) (s : ℝ) := poly k^100/√s
def adjust (k : ℕ) (s : ℝ) (m x y : Pt) :=
  -(radius2 x y + span k*(radius2 m x/s))/(2*s)

theorem unit_sq (hs : smooth k ≤ s) : unitStep k s ^2 = poly k^200/s := by
  rw [unitStep,div_pow,← pow_mul,sq_sqrt (positive hs).le]

theorem unit_small (h : Large k) (hs : smooth k ≤ s) : unitStep k s ≤ 1/10 := by
  have p := positive hs
  rw [unitStep,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  apply (pmul h.big (by norm_num) (by decide : 100 < 3200)).trans
  rw [le_sqrt (by have := poly_pos k; positivity) p.le,← pow_mul]
  exact hs

theorem cube_small (h : Large k) (hs : smooth k ≤ s) :
    100*unitStep k s^3 ≤ 1/(poly k^100*s) := by
  have p := positive hs
  have b := poly_pos k
  have j : 100*poly k^400 ≤ √s := by
    apply (pmul h.big (by norm_num) (by decide : 400 < 3200)).trans
    rw [le_sqrt (by positivity) p.le,← pow_mul]
    exact hs
  rw [pow_succ,unit_sq hs,unitStep]
  field_simp
  convert j using 1

end BorderRank.Exceptional.Line
