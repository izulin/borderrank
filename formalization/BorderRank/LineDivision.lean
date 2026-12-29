import BorderRank.LineResidual

/-! The denominator correction for one step. The product of the
linear terms remains explicit so that the covariance can cancel the drift. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

theorem divide_cubic {v A B C D : ℝ} (hv : 0 ≤ v) (sm : v ≤ 1/10)
    (a : |A| ≤ v) (b : |B| ≤ v^2) (c : |C| ≤ v) (d : |D| ≤ v^2) :
    |(1+A+B)/(1+C+D)-(1+(A-C)*(1-C)+B-D)| ≤ 100*v^3 := by
  have h : v^2 ≤ v/10 := by linarith only [mul_le_mul_of_nonneg_left sm hv]
  have cd : |C+D| ≤ 2*v := (abs_add_le _ _).trans (by linarith only [c,d,h,hv])
  have p : 1/2 ≤ 1+C+D := by linarith only [abs_le.mp cd,sm]
  have f : 0 < 1+C+D := by linarith
  have r : |A-C| ≤ 2*v := (abs_sub _ _).trans (by linarith only [a,c])
  have z : |B-D-(A-C)*C| ≤ 4*v^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [abs_sub B D,b,d,mul_le_mul r c (abs_nonneg _) (by positivity)]
  have w : |(A-C)*D| ≤ 2*v^3 := by
    rw [abs_mul]
    exact (mul_le_mul r d (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e : |(B-D-(A-C)*C)*(C+D)| ≤ 8*v^3 := by
    rw [abs_mul]
    exact (mul_le_mul z cd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ f
  rw [← abs_of_pos f,← abs_mul,abs_of_pos f,sub_mul,div_mul_cancel₀ _ f.ne']
  rw [abs_le]
  constructor <;>linarith only [abs_le.mp w,abs_le.mp e,
    mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ v^3),show 0 ≤ v^3 by positivity]

theorem division {v A B C D : ℝ} (h : Large k) (hv : 0 ≤ v) (sm : v ≤ 1/poly k^3190)
    (a : |A| ≤ poly k^50*v) (b : |B| ≤ poly k^90*v^2)
    (c : |C| ≤ poly k^50*v) (d : |D| ≤ poly k^90*v^2) :
    1/2 ≤ 1+C+D ∧ |(1+A+B)/(1+C+D)-(1+(A-C)*(1-C)+B-D)| ≤ v^2 := by
  have p := poly_pos k
  have m : 100*poly k^150*v ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 100*poly k^150)).trans
    rw [mul_one_div,div_le_one (by positivity)]
    exact pmul h.big (by norm_num) (by decide)
  have small : poly k^50*v ≤ 1/10 := by
    linarith only [mul_le_mul_of_nonneg_right (pmono k (by decide : 50 ≤ 150)) hv,m]
  have e : poly k^90*v^2 ≤ (poly k^50*v)^2 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pmono k (by decide)) (sq_nonneg _)
  constructor
  · have z := pow_le_pow_left₀ (by positivity) small 2
    linarith only [abs_le.mp c,abs_le.mp d,e,z,small]
  apply (divide_cubic (by positivity) small a (b.trans e) c (d.trans e)).trans
  rw [mul_pow,← pow_mul,show 50*3=150 by rfl]
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg v)]

end BorderRank.Exceptional.Line
