import BorderRank.FlowControlCross
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale Steering GoodPath
open Shape (Direction)


namespace MotionProof
variable {s : Scale} {g : Direction} {y d : Triple} {k h a b ε : ℝ} {μ : Law Position}
  {x : Position}


/-- The linear functional assigning the price adjustment to a displacement. -/
def adjustment (z y : Triple) (a b : ℝ) : Triple :=
  a • radial z y + b • angular z y

def base (y : Triple) (k : ℝ) : Triple := (-k/2) • y

def center (v : Triple) : Triple := fun i => v i-total v/3

def tilt (z y : Triple) (k a b : ℝ) : Triple :=
  center (adjustment z y a b - (4:ℝ) • (arm z * base y k))

def bias (z y : Triple) (k a b : ℝ) : Triple :=
  base y k + (1/8:ℝ) • tilt z y k a b

theorem adj_eq (z y X : Triple) (V a b : ℝ) :
    mark z y X V a b = V + dot (adjustment z y a b) X := by
  rw [mark,r_eq,a_eq]
  simp only [dot,adjustment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem centered (v : Triple) : total (center v) = 0 := by
  simp only [center,total]
  ring

theorem center_dot (v : Triple) {X : Triple} (hX : total X = 0) :
    dot (center v) X = dot v X := by
  simp only [center,dot]
  unfold total at hX
  linear_combination -(total v/3)*hX

theorem center_norm (v : Triple) : ‖center v‖ ≤ 2*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_eq_abs,center]
  have ht : |total v| ≤ 3*‖v‖ := by
    rw [total,abs_le]
    constructor <;> linarith only [abs_le.mp (coord_le v 0),abs_le.mp (coord_le v 1),
      abs_le.mp (coord_le v 2)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (coord_le v i),abs_le.mp ht]

theorem bias_total (z : Triple) (k a b : ℝ) (hy : total y = 0) : total (bias z y k a b) = 0 := by
  rw [bias,total_add,base,total_smul,hy,tilt,total_smul,centered]
  ring

theorem tilt_eq (z y : Triple) (k a b : ℝ) {X : Triple} (hX : total X = 0) :
    dot (adjustment z y a b) X - 4*dot (arm z*bias z y k a b) X =
      dot (tilt z y k a b) X - dot (arm z*tilt z y k a b) X / 2 := by
  have eq : dot (tilt z y k a b) X = _ := center_dot
    (adjustment z y a b - (4:ℝ) • (arm z * base y k)) hX
  rw [eq]
  simp only [bias,dot,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def drift (z l d : Triple) := 2*dot l d - 4*dot (arm z*d) d

theorem gain_id (z l d v : Triple) :
    drift z l (d + (1/8:ℝ) • v) = drift z l d + dot (l-(4:ℝ) • (arm z*d)) v/4 -
      dot (arm z*v) v/16 := by
  simp only [drift,dot,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem gain_low (g : Direction) (y : Triple) (k a b : ℝ) :
    -k^2*(dist g.z y/2+skew g.z y)-2*k*(a*dist g.z y+b*skew g.z y) +
      ‖tilt g.z y k a b‖^2/16 ≤ drift g.z (adjustment g.z y a b) (bias g.z y k a b) := by
  let v := tilt g.z y k a b
  have lower : ‖v‖^2 ≤ dot v v := by
    simpa only [dot,Fin.sum_univ_three,sq] using norm_square_bound v
  have eq : dot v v = dot (adjustment g.z y a b - (4:ℝ) • (arm g.z*base y k)) v :=
    center_dot _ (centered _)
  have e₁ : dot (adjustment g.z y a b) y = a*(2*dist g.z y)+b*(2*skew g.z y) := by
    simpa only [mark,shiftR,shiftA,zero_add,dist,skew] using (adj_eq g.z y y 0 a b).symm
  have e₂ : dot (arm g.z*base y k) (base y k) = k^2/4 * (dist g.z y/2+skew g.z y) := by
    simp only [dist,skew,an,base,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,dot]
    ring
  rw [bias,gain_id,← eq,drift,e₂,base,dot_smul,e₁]
  change _ + ‖v‖^2/16 ≤ _
  linarith only [lower,(le_abs_self _).trans (arm_dot g v v)]

theorem smul_bound {i j : ℤ} {v : Triple} {t : ℝ} (ht : s.B k i t) (hv : s.O j ‖v‖) :
    s.B k (i+j) ‖t • v‖ := by
  rw [norm_smul,norm_eq_abs]
  exact (ht.right hv).dom (by simp)

theorem add_bound {i j : ℤ} {v u : Triple} (hv : s.B k i ‖v‖) (hu : s.B k j ‖u‖) :
    s.B k (max i j+1) ‖v+u‖ :=
  (hv.sum hu).dom (by rw [abs_of_nonneg (norm_nonneg _)];exact
    (norm_add_le _ _).trans (le_abs_self _))

namespace Rates
variable (r : Rates s g y k h a b)
include r

theorem adj : s.B k 3284 ‖adjustment g.z y a b‖ :=
  add_bound (smul_bound r.ha r.radius) (smul_bound r.hb r.angle)

theorem base_bound : s.B k 3202 ‖base y k‖ := by
  have hb : s.B k 1 (-k/2) :=
    ((B.self (s:=s) r.pos).right (B.scalar (-1/2))).eq (by ring)
  exact smul_bound hb r.size

theorem tilt_bound : s.B k 3286 ‖tilt g.z y k a b‖ := by
  have ha : s.B k 3202 ‖arm g.z*base y k‖ :=
    r.base_bound.dom (by simpa using arm_le g (base y k))
  have hb : s.B k 3203 ‖(-4:ℝ) • (arm g.z*base y k)‖ := by
    rw [norm_smul,norm_eq_abs]
    exact ((B.scalar (s:=s) (-4)).left ha).dom (by norm_num)
  have h₁ := (B.scalar (s:=s) 2).left (add_bound r.adj hb)
  apply h₁.dom
  rw [abs_of_nonneg (norm_nonneg _),tilt,sub_eq_add_neg,← neg_smul]
  exact (center_norm _).trans (le_abs_self _)

theorem bias_bound : s.B k 3295 ‖bias g.z y k a b‖ := by
  have h₁ : s.B k 3287 ‖(1/8:ℝ) • tilt g.z y k a b‖ := by
    rw [norm_smul,norm_eq_abs]
    exact ((B.scalar (s:=s) (1/8)).left r.tilt_bound).dom (by norm_num)
  exact (add_bound r.base_bound h₁).up

theorem admissible : ‖bias g.z y k a b‖ ≤ g.c := by
  have h₁ := (le_abs_self _).trans (r.bias_bound.erase r.small).abs
  have h₂ : s.p (-1) ≤ g.c := by
    apply le_of_mul_le_mul_left _ s.pos
    rw [← s.first,s.product]
    rw [show (1:ℤ)+(-1) = 0 by decide,s.zero,s.first]
    exact r.cap
  exact h₁.trans ((s.mono (by decide)).trans h₂)

end Rates
end MotionProof
end BorderRank.Tripod.Capped.Rect.HeatFlow
