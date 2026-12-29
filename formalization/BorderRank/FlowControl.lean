import BorderRank.FlowControlBias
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


/-- Work paid by the chosen bias. The gain in the mean dominates the
variance of the residual linear functional. -/
def work (g : Direction) (y : Triple) (h a b : ℝ) (x z : Position) :=
  mark g.z y (stepShape g.z x z) (stepPrice g.z h x z) a b

namespace Draw

theorem mean (r : Draw s g y k h a b d x ε μ) :
    s.B k 207 (μ.expect (work g y h a b x)-h*drift g.z (adjustment g.z y a b) d) := by
  let v := avg μ (stepShape g.z x) - (2*h) • d
  have hn : s.O (-3090) ‖v‖ := by
    apply B.of_pos (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (s.pp _).le).mpr
    intro i
    rw [norm_eq_abs]
    exact (r.first i).abs
  have hd : s.B k 195 (dot (adjustment g.z y a b) v) :=
    (((B.scalar (s:=s) 3).left r.adj).right hn).dom ((dot_le _ _).trans (le_abs_self _))
  apply (r.mean_price.add hd (k:=207)).eq
  have eq : μ.expect (work g y h a b x) = μ.expect (stepPrice g.z h x) +
      dot (adjustment g.z y a b) (avg μ (stepShape g.z x)) := by
    unfold work
    simp only [adj_eq,Law.expect_add,avg_dot]
  rw [eq,drift,show v = avg μ (stepShape g.z x) - (2*h) • d from rfl,dot_sub,dot_smul]
  ring

theorem work_le (g : Direction) (y : Triple) (k h a b : ℝ) (x z : Position) :
    let v := tilt g.z y k a b
    let d := MotionProof.bias g.z y k a b
    let X := stepShape g.z x z
    work g y h a b x z ^2 ≤
      2*(stepPrice g.z h x z + 4*dot (arm g.z*d) X)^2 + 50*‖v‖^2*‖X‖^2 := by
  intro v d X
  have hX : total X = 0 := by
    rw [show X = stepShape g.z x z from rfl,stepShape,total_sub,total_coordinate g.positive g.normalized,
      total_coordinate g.positive g.normalized,sub_self]
  let J := stepPrice g.z h x z + 4*dot (arm g.z*d) X
  let u := dot v X - dot (arm g.z*v) X/2
  have h₁ : work g y h a b x z = J + u := by
    have hi : dot (adjustment g.z y a b) X - 4*dot (arm g.z*d) X = u :=
      tilt_eq g.z y k a b hX
    change mark g.z y X _ _ _ = _
    rw [adj_eq]
    unfold J
    linarith only [hi]
  have h₂ : |u| ≤ 5*‖v‖*‖X‖ := by
    unfold u
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (dot_le v X),abs_le.mp (arm_dot g v X),
      mul_nonneg (norm_nonneg v) (norm_nonneg X)]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  rw [h₁]
  change (J+u)^2 ≤ 2*J^2 + _
  linarith only [sq_nonneg (J-u),h₃]

theorem payment (r : Draw s g y k h a b (MotionProof.bias g.z y k a b) x ε μ) :
    μ.expect (fun z => work g y h a b x z ^2) ≤
      2*(s.p 205*k) + 200*h*‖tilt g.z y k a b‖^2 := by
  apply (μ.mono (work_le g y k h a b x)).trans
  rw [Law.expect_add,Law.expect_mul,Law.expect_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (r.est.square.trans ((le_abs_self _).trans r.price.le))
      (by norm_num)
  · linarith only [mul_le_mul_of_nonneg_left r.variance (sq_nonneg ‖tilt g.z y k a b‖)]

theorem motion (r : Draw s g y k h a b (MotionProof.bias g.z y k a b) x ε μ) :
    Motion s μ g x y k h a b := by
  refine ⟨r.path,r.radial_mean.up,r.angle_mean,r.radius_second,r.angle_second,r.price_le_one,?_⟩
  change _ + _*μ.expect (fun z => work g y h a b x z ^2) ≤ μ.expect (work g y h a b x) + _
  have err : (1/10^10)*2*(s.p 205*k)+s.p 207*k ≤ s.p 610*k := by
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ r.pos
    linarith only [s.mono (show (205:ℤ) ≤ 207 by decide),s.pp 207,
      show 10^40*s.p 207 ≤ s.p 208 from s.grow _,s.mono (show (208:ℤ) ≤ 610 by decide)]
  linarith only [r.payment,abs_le.mp r.mean.le,err,
    mul_le_mul_of_nonneg_left (gain_low g y k a b) r.h₀.le,
    mul_nonneg r.h₀.le (sq_nonneg ‖tilt g.z y k a b‖)]

end Draw
end MotionProof

theorem control : Control := by
  intro s g y k h a b hg hy hr hk hs hlo hhi ha hb
  have r : MotionProof.Rates s g y k h a b := ⟨hg,hy,hr,hk,hs,hlo,hhi,ha,hb⟩
  refine ⟨MotionProof.bias g.z y k a b,MotionProof.bias_total g.z k a b hy,r.admissible,?_⟩
  intro x ε μ h₀ h₁ est
  exact MotionProof.Draw.motion ⟨r,r.bias_bound,h₀,h₁,est⟩

end BorderRank.Tripod.Capped.Rect.HeatFlow
