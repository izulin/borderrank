import BorderRank.LineCancel
import BorderRank.LineCombined
import BorderRank.LineDivision
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
def change (k : ℕ) (s : ℝ) (m X Y : Pt) :=
  G (s-span k) m Y / G s m X - 1 - lin (gradK s m X) X Y

theorem change_eq (hs : smooth k ≤ s) (m X Y : Pt) :
    change k s m X Y = rem k s m X Y / G s m X := by
  have q := G_pos (positive hs) m X
  simp only [rem,change,G1,gradK,lin,Fintype.sum_bool]
  field_simp

namespace Lens
variable (a : Lens k u (atPoint H x) s v)
  (est : Estimates k H γ (velocity u k (atPoint H x)) x μ)
include a est

theorem mixed :
    (∀ Y, ‖Y-atPoint H x‖ ≤ poly k*span k →
      |rest k u (atPoint H x) Y| ≤ poly k^90*v^2) ∧
    |μ.expect (fun y => rest k u (atPoint H x) (atPoint H y))| ≤
      100*poly k^14*v^2 := by
  rw [a.eqn]
  exact combined a.toLarge a.ok a.lo a.hi
    (residual_bound a.toLarge est (cross_bound a.toLarge a.ok est))

theorem mainTerm (c : Close k s m (atPoint H x)) :
    (∀ Y, ‖Y-atPoint H x‖ ≤ poly k*span k →
      |change k s m (atPoint H x) Y| ≤ poly k^90*v^2) ∧
    |μ.expect (fun y => change k s m (atPoint H x) (atPoint H y))| ≤
      100*poly k^14*v^2 := by
  have q := G_pos (positive a.lo) m (atPoint H x)
  constructor
  · intro Y l
    rw [change_eq a.lo,abs_div,abs_of_pos q]
    apply (div_le_div_of_nonneg_right (remBig a.toLarge a.lo c l) q.le).trans
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left a.lower
      (by positivity : 0 ≤ poly k^90))
  simp_rw [change_eq a.lo]
  rw [Law.expect_div,abs_div,abs_of_pos q]
  have i := remMean a.toLarge est (cross_bound a.toLarge a.ok est) a.lo c
  apply (div_le_div_of_nonneg_right i q.le).trans
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left a.lower
    (by positivity : 0 ≤ 100*poly k^14))

theorem driftBound (c : Close k s m (atPoint H x)) :
    μ.expect (fun y =>
      G (s-span k) m (atPoint H y) *
        (u.raw (smooth k) (atPoint H x)/u.raw (smooth k-span k) (atPoint H y))) ≤
      G s m (atPoint H x) * (1 + span k/poly k^6*v^2) := by
  let p := atPoint H x
  let N := G s m p
  let D := u.raw (smooth k) p
  let A := lin (gradK s m p) p
  let B := change k s m p
  let C := lin (vel u k p) p
  let F := rest k u p
  let R (y) := (1+A y+B y)/(1+C y+F y)
  have hn : 0 < N := G_pos (positive a.lo) m p
  have hd : 0 < D := u.positive (smooth_pos _).le p
  have e (y) : G (s-span k) m y * (D/u.raw (smooth k-span k) y) = N*R y := by
    have d := u.positive (step_time a.toLarge (le_refl _)).le y
    have den : 1+C y+F y = u.raw (smooth k-span k) y / D := by
      unfold C F D;dsimp only [lin,vel,rest];ring
    have num : 1+A y+B y = G (s-span k) m y/N := by unfold A B N change;ring
    unfold R;rw [num,den];field_simp
  have b := a.mainTerm est c
  have f := a.mixed est
  have z := average_abs
    (f:=fun y => R (atPoint H y) -
      (1+(A (atPoint H y)-C (atPoint H y))*(1-C (atPoint H y))+
        B (atPoint H y)-F (atPoint H y))) est.path
    (fun y hy => (division a.toLarge a.pos.le a.cap
      (lin_le (r:=gradK s m p) a.toLarge a.pos.le (a.grad c) hy.1) (b.1 _ hy.1)
      (lin_le (r:=vel u k p) a.toLarge a.pos.le a.coord hy.1) (f.1 _ hy.1)).2)
  change μ.expect (fun y => G _ m _ * (D/_)) ≤ N*_
  simp_rw [e]
  rw [Law.expect_mul]
  apply mul_le_mul_of_nonneg_left _ hn.le
  have i := a.linearMean est c
  simp only [Law.expect_sub,Law.expect_add,Law.expect_const] at z
  have j := mul_le_mul_of_nonneg_right (enough a.toLarge) (sq_nonneg v)
  have l := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=14) (poly_ge k)) (sq_nonneg v)
  dsimp only [p,A,B,C,F] at z i
  linarith only [abs_le.mp z,abs_le.mp i,abs_le.mp b.2,abs_le.mp f.2,j,l,sq_nonneg v]
end Lens
end BorderRank.Exceptional.Line
