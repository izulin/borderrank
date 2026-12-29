import BorderRank.ExceptionalUnbiased

/-! # The covariance of the observed split, against an arbitrary positive weight -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod.Capped Real Steering
variable {z d : Triple} {as : List Move} {p h ε : ℝ}

namespace Segment

variable (f : Segment p h ε z as)
include f

theorem cross (x : Position) (i j : Fin 3) :
    |(Move.proxy as x).expect (fun u => step z x u.pos i * step z x u.pos j) -
      (Move.proxy as x).expect (fun u => u.M i * u.M j)| ≤ 10^10 := by
  let μ := Move.proxy as x
  let X (u : Tracked) := step z x u.pos
  have pp := zero_le_one.trans f.one
  have hh := zero_le_one.trans f.long
  have pe := f.nonneg
  have u (y : Tracked) (hy : total y.M = 0 ∧ ‖X y‖ ≤ 4*p*h) :
      |X y i*X y j-y.M i*y.M j| ≤
      (8*p^2*h)*‖err z h x y‖ + p^2*‖err z h x y‖^2 := by
    let D := proj z (err z h x y)
    have hd : ‖D‖ ≤ p*‖err z h x y‖ :=
      (proj_le _ _).trans (mul_le_mul_of_nonneg_right f.proj_bound (norm_nonneg _))
    have hm : y.M = X y-D := by
      unfold X
      rw [(step_err f.toRegular h x hy.1).1]
      exact (add_sub_cancel_right _ _).symm
    have u₁ (a b) : |X y a*D b| ≤ 4*p*h*(p*‖err z h x y‖) := by
      rw [abs_mul]
      exact mul_le_mul ((coord_le _ _).trans hy.2) ((coord_le _ _).trans hd)
        (abs_nonneg _) (by positivity)
    have u₂ : |D i*D j| ≤ (p*‖err z h x y‖)^2 := by
      rw [abs_mul,pow_two]
      exact mul_le_mul ((coord_le _ _).trans hd) ((coord_le _ _).trans hd)
        (abs_nonneg _) (by positivity)
    rw [hm,Pi.sub_apply,Pi.sub_apply,abs_le]
    constructor <;> linarith only [abs_le.mp (u₁ i j),abs_le.mp (u₁ j i),abs_le.mp u₂]
  rw [← Law.expect_sub]
  apply (μ.abs_expect _).trans
  apply le_trans (Law.mono_on (pair_universal (proxy_center as x)
    (lifted (path f.toRegular f.long f.time x))) u)
  rw [Law.expect_add,Law.expect_mul,Law.expect_mul]
  have qb : p^2*h*ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.one (show 2 ≤ (4:ℕ) by decide)) hh)
    pe).trans f.precise
  have qc : p^2*ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg p) f.long) pe).trans qb
  linarith only [mul_le_mul_of_nonneg_left (f.err_mean x)
    (show 0 ≤ p^2*h by positivity),mul_le_mul_of_nonneg_left (f.err_square x) (sq_nonneg p),qb,qc]

theorem wire_mean (x : Position) :
    ‖avg (Move.proxy as x) (fun u => u.pos.gain) - x.gain - h • side z‖ ≤ 1050 := by
  have eq : avg (Move.proxy as x) (fun u => u.pos.gain) - x.gain - h • side z =
      avg (Move.proxy as x) (err z h x) +
      gain z (avg (Move.proxy as x) (Move.centered x)) := by
    unfold err
    rw [avg_sub,avg_sub,avg_const,avg_gain,avg_add,avg_const,gain_add,gain_smul,gain_self]
    abel
  have hl := (avg_bound _ _).trans (f.err_mean x)
  have hu := (gain_le z _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left f.toRegular.zle (by norm_num : (0:ℝ) ≤ 4))
      (avg_centered_le as x) (norm_nonneg _) (by norm_num))
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add hl hu).trans (by linarith [f.small]))

theorem trace {B : ℝ} (hw : ∀ i, 0 ≤ d i ∧ d i ≤ B) (x : Position) :
    |(Move.run as x).expect (fun y => quad d (step z x y)) - 2*h*dot d (side z)| ≤
      10^12 * B := by
  have pb := (hw 0).1.trans (hw 0).2
  have hp : ‖d‖ ≤ B := (pi_norm_le_iff_of_nonneg pb).mpr
    (fun i => by rw [norm_eq_abs,abs_of_nonneg (hw i).1]; exact (hw i).2)
  have q : quad d 0 = 0 := by simp [quad]
  have ht := Move.trace_walk hw as ⟨x,0⟩
  change Move.deficit _ _ ≤ (Move.proxy as x).expect _ ∧
    (Move.proxy as x).expect _ ≤ Move.deficit _ _ + _ at ht
  unfold Move.deficit at ht
  simp only [q,sub_zero,Law.expect_sub,Law.expect_mul,avg_dot] at ht
  have hv := (dot_le d _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤3))
      (f.wire_mean x) (norm_nonneg _) (by positivity))
  rw [dot_sub,dot_sub,dot_smul] at hv
  have hz := (Move.proxy as x).quad_transfer hw Tracked.M (fun u => step z x u.pos) (f.cross x)
  rw [← proxy_expect,abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hz,ht,pb,
    mul_le_mul_of_nonneg_left (f.mesh.trans f.small) pb]

end Segment

def radial (z y : Triple) := (y 0^2/z 0 + y 1^2/z 1+y 2^2/z 2)/4

def grad (z y : Triple) : Triple := fun i => y i/(2*z i)

def metric (z : Triple) : Triple := fun i => (1/z (i+1)+1/z (i+2))/16

def weight (w : Triple) : Triple := fun i => (w (i+1)-w (i+2))^2/4

theorem radial_expand (z y x : Triple) :
    radial z (y+x) = radial z y + (dot (grad z y) x + radial z x) := by
  simp only [radial,dot,Pi.add_apply,grad,div_eq_mul_inv,mul_inv_rev]
  ring

theorem radial_eq (z y : Triple) (hy : total y = 0) : quad (metric z) y = radial z y := by
  norm_num [quad,metric,radial,Fin.add_def,div_eq_mul_inv]
  unfold total at hy
  linear_combination -(y 0*(z 0)⁻¹+y 1*(z 1)⁻¹+y 2*(z 2)⁻¹)/4 * hy

theorem linear_sq (w x : Triple) (hx : total x = 0) : quad (weight w) x = dot w x ^2 := by
  norm_num [quad,weight,dot,Fin.add_def]
  unfold total at hx
  linear_combination -(w 0^2*x 0+w 1^2*x 1+w 2^2*x 2) * hx

theorem radial_trace (a : Regular p z) : 2*dot (metric z) (side z) = 1 := by
  have A := a.pos 0
  have B := a.pos 1
  have C := a.pos 2
  have H := a.total
  unfold total at H
  norm_num [dot,metric,side,Fin.add_def]
  field_simp
  linarith

theorem linear_trace (a : Regular p z) {y : Triple} (hy : total y = 0) :
    dot (weight (grad z y)) (side z) = radial z y := by
  have A := a.pos 0
  have B := a.pos 1
  have C := a.pos 2
  have H := a.total
  unfold total at H hy
  norm_num [dot,grad,weight,side,radial,Fin.add_def]
  calc
    _ = (y 0^2/(4*z 0)+y 1^2/(4*z 1)+y 2^2/(4*z 2))*(z 0+z 1+z 2) -
        (y 0+y 1+y 2)^2/4 := by field_simp; ring
    _ = _ := by rw [H,hy];ring

end BorderRank.Exceptional.Planar
