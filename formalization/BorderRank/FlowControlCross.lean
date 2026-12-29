import BorderRank.FlowControlScale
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


theorem sum_three {i : ℤ} {v : ℝ} {f : Fin 3 → ℝ} (p : ∀ j, s.B v i (f j)) :
    s.B v (i+2) (∑ j, f j) := by
  rw [Fin.sum_univ_three]
  exact ((p 0).sum (p 1)).add (p 2) (by omega) (by omega)

def cov (z : Triple) (h : ℝ) (i j : Fin 3) := ((if i=j then 2*z i else 0)-2*z i*z j)*h

theorem radial_cov (g : Direction) {y : Triple} (hy : total y = 0) (h : ℝ) (j : Fin 3) :
    (∑ i, radial g.z y i * cov g.z h i j) = h*y j := by
  have e (i : Fin 3) : radial g.z y i * cov g.z h i j =
      (if i=j then y i*h else 0)-y i*(g.z j*h) := by
    unfold radial cov
    have hi := g.positive i
    split <;> field_simp
    ring
  simp only [e,sum_sub_distrib,← sum_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  have h₁ : ∑ i, y i = 0 := by rw [Fin.sum_univ_three];exact hy
  rw [h₁,zero_mul,sub_zero,mul_comm]

theorem radial_diag (g : Direction) (h : ℝ) :
    (∑ i, (1/(4*g.z i))*cov g.z h i i) = h := by
  have e (i : Fin 3) : (1/(4*g.z i))*cov g.z h i i = h/2-h/2*g.z i := by
    have hi := g.positive i
    rw [cov,ite_eq_left rfl]
    field_simp
    ring
  simp only [e,sum_sub_distrib,← mul_sum,g.total,Fin.sum_univ_three]
  linarith only [congrArg (fun r => h*r) g.normalized]

theorem arm_diag (g : Direction) (h : ℝ) :
    (∑ i, arm g.z i * cov g.z h i i) = h/2 := by
  have hi := price_normalized g.z g.positive g.normalized
  have ht := g.normalized
  unfold total at ht
  have he := congrArg (fun r => 2*h*(arm g.z 0*g.z 0+arm g.z 1*g.z 1+arm g.z 2*g.z 2)*r) ht
  norm_num [Fin.sum_univ_three,arm,cov,Fin.reduceAdd,dot,side] at hi he ⊢
  linear_combination h/2 * hi - he

namespace Draw
variable (r : Draw s g y k h a b d x ε μ)
include r

theorem diagonal {u : Triple} (hu : ∀ i, |u i| ≤ s.q) :
    s.O 386 (μ.expect (fun z => dot (u*stepShape g.z x z) (stepShape g.z x z)) -
        ∑ i, u i * cov g.z h i i) := by
  have eq (X : Triple) : dot (u*X) X = ∑ i, u i*(X i*X i) := by
    simp only [dot,Pi.mul_apply,Fin.sum_univ_three,mul_assoc]
  simp only [eq,Law.expect_sum,Law.expect_mul,← sum_sub_distrib,← mul_sub]
  refine sum_three (i:=384) fun j => ?_
  exact (B.of_abs (show |u j| ≤ s.p 1 by rw [s.first];exact hu j)).left (r.cross j j)

theorem radial_mean :
    s.O 390 (μ.expect (fun z => dist g.z (stepShape g.z x z))-h) := by
  let u : Triple := fun i => 1/(4*g.z i)
  have hu (i : Fin 3) : |u i| ≤ s.q := by
    have hp := g.positive i
    rw [show u i = 1/(4*g.z i) from rfl,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [r.cap,mul_le_mul_of_nonneg_left (g.lower i) s.pos.le]
  have hi := r.diagonal hu
  have he : (∑ i, u i * cov g.z h i i) = h := radial_diag g h
  have e (X : Triple) : dist g.z X = dot (u*X) X := by
    simp only [dist,met,Fin.sum_univ_three,dot,u,Pi.mul_apply]
    ring
  rw [he] at hi
  simp only [e]
  exact hi.up

theorem angle_mean :
    s.O 410 (μ.expect (fun z => skew g.z (stepShape g.z x z))) := by
  have hu := r.diagonal (u:=arm g.z) (fun i => (ar_bound _ _).trans s.one)
  rw [arm_diag] at hu
  have h₁ := hu.diff ((B.scalar (s:=s) (1/2)).left r.radial_mean)
  apply (h₁.up (j:=410)).eq
  simp only [skew,an,dist,Law.expect_sub,Law.expect_div]
  ring

theorem variance :
    μ.expect (fun z => ‖stepShape g.z x z‖^2) ≤ 4*h := by
  apply (μ.mono (fun z => dist_low g (stepShape g.z x z))).trans
  rw [Law.expect_mul]
  linarith only [abs_le.mp r.radial_mean.abs,r.low,s.mono (show (390:ℤ) ≤ 740 by decide)]

theorem mixed {v : Triple} (hv : s.O 3203 ‖v‖) :
    s.O 6795 (μ.expect (fun z => shiftR g.z y (stepShape g.z x z) * dot v (stepShape g.z x z)) -
       h*dot v y) := by
  have eq₁ (X : Triple) : shiftR g.z y X * dot v X =
      ∑ j, ∑ i, v j * (radial g.z y i * (X i * X j)) := by
    rw [r_eq]
    simp only [dot,Fin.sum_univ_three]
    ring
  have eq₂ : h*dot v y = ∑ j, ∑ i, v j * (radial g.z y i * cov g.z h i j) := by
    simp only [← mul_sum,radial_cov g r.cent,Fin.sum_univ_three,dot]
    ring
  simp only [eq₁,eq₂,Law.expect_sum,Law.expect_mul,← sum_sub_distrib,← mul_sub]
  have step (i j : Fin 3) := (norm_coord hv j).left ((norm_coord r.radius i).left (r.cross i j))
  apply B.up (i:=6792)
  exact sum_three (i:=6790) (fun j => sum_three (i:=6788) (fun i => step i j))

theorem radius_second :
    s.O 6795 (μ.expect (fun z => shiftR g.z y (stepShape g.z x z)^2)-2*h*dist g.z y) := by
  apply (r.mixed (r.radius.up (j:=3203))).eq
  simp only [sq,← r_eq,shiftR,dist]
  ring

theorem angle_second :
    s.O 6795 (μ.expect (fun z => shiftR g.z y (stepShape g.z x z) *
       shiftA g.z y (stepShape g.z x z))-2*h*skew g.z y) := by
  apply (r.mixed r.angle).eq
  simp only [← a_eq,shiftA,skew]
  ring

end Draw
end MotionProof
end BorderRank.Tripod.Capped.Rect.HeatFlow
