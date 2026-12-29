import BorderRank.LineKernel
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
namespace Lens
variable (a : Lens k u (atPoint H x) s v)
  (est : Estimates k H γ (velocity u k (atPoint H x)) x μ)
include a est

theorem distantBound (c : ¬Close k s m (atPoint H x)) :
    μ.expect (fun y =>
      G (s-span k) m (atPoint H y) *
        (u.raw (smooth k) (atPoint H x)/u.raw (smooth k-span k) (atPoint H y))) ≤
      dust k * G (2*s) m (atPoint H x) := by
  rw [← μ.expect_const (dust _ * _)]
  refine Law.mono_on est.path ?_
  intro y hy
  have e := far a.toLarge a.lo hy.1 c
  let p := atPoint H x
  let Y := atPoint H y
  have f := (a.mixed est).1 Y hy.1
  have d := lin_le (r:=vel u k p) a.toLarge a.pos.le a.coord hy.1
  have j := division a.toLarge a.pos.le a.cap d f d f
  have t : 1/2 ≤ u.raw (smooth k-span k) Y / u.raw (smooth k) p := by
    apply j.1.trans_eq
    simp only [lin,vel,rest,p];ring
  have z := u.positive (step_time a.toLarge (le_refl _)).le Y
  have i := u.positive (smooth_pos k).le p
  have b : u.raw (smooth k) p / u.raw (smooth k-span k) Y ≤ 2 := by
    rw [div_le_iff₀ z]
    linarith only [(le_div_iff₀ i).mp t]
  apply (mul_le_mul e b (div_pos i z).le
    (mul_pos (exp_pos _) (G_pos (mul_pos (by norm_num) (positive a.lo)) _ _)).le).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (G_pos (mul_pos (by norm_num) (positive a.lo)) _ _).le
  have h : 2 ≤ exp (900*poly k) := by linarith [add_one_le_exp (900*poly k),poly_ge k]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (by
    rw [← exp_add,dust];congr 1;ring)
end Lens

theorem drift : Drift := by
  intro k H γ x μ u s h f lo hi _ est m
  let r := ratio u k (atPoint H x) + 1/s
  have rp : 0 < r := add_pos_of_nonneg_of_pos Lens.rate (one_div_pos.mpr (positive lo))
  have a : Lens k u (atPoint H x) s (√r) := ⟨h,f,lo,hi,sqrt_pos.mpr rp,sq_sqrt rp.le⟩
  simp_rw [G_symm _ _ m]
  rw [← a.eqn]
  by_cases c : Close k s m (atPoint H x)
  · exact (a.driftBound est c).trans (le_add_of_nonneg_right (mul_pos (dust_pos _)
      (G_pos (mul_pos (by norm_num) (positive lo)) _ _)).le)
  exact (a.distantBound est c).trans (le_add_of_nonneg_left (mul_nonneg
    (G_pos (positive lo) _ _).le (by have := span_pos k;positivity)))
end BorderRank.Exceptional.Line
