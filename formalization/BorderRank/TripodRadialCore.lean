import BorderRank.TripodNoise
import BorderRank.HeatMoments

/-! Sharp scale bounds for the radial Taylor expansion. In the second
moment all fixed factors are absorbed in a single power of the scale. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Finset Real Steering GoodPath Scale
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

namespace RingEst
variable {s : Scale} {k h r ε : ℝ} {y d : Triple}
  {x : Position} {μ : Law Position}

theorem offset_zero (α : ℝ) (x : Position) : total (offset α x) = 0 := by
  have he := total_coordinate thirds_pos thirds_total x
  unfold total at *
  norm_num [offset]
  linarith

theorem radius_norm (hy : 3/4*dot y y ≤ s.p 6400) : ‖y‖ ≤ 2*s.p 3200 := by
  have hv := norm_square_bound y
  rw [Fin.sum_univ_three] at hv
  have h₁ : s.p 3200 * s.p 3200 = s.p 6400 := s.product _ _
  unfold dot at hy
  nlinarith only [hv,hy,h₁,s.pp 3200]

theorem control_norm (hy : 3/4*dot y y ≤ s.p 6400) (hk : 0 ≤ k) (hk' : k ≤ s.p (-6300)) :
    ‖(-k/2) • y‖ ≤ s.p (-3100) := by
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hk,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hk' (by norm_num : (0:ℝ) ≤ 2))
    (radius_norm hy) (norm_nonneg _) (div_nonneg (s.pp _).le (by norm_num))).trans
  rw [show s.p (-6300) / 2 * (2*s.p 3200) = s.p (-6300)*s.p 3200 by ring,s.product]
  exact le_rfl

theorem scale_mean (ht : s.O 750 h) (hd : s.O (-3100) ‖d‖) (he : s.O (-6300) ε)
    (est : Estimates phaseK h ε d x μ) (i : Fin 3) :
    |μ.expect (fun z => stepShape x z i) - 2*h*d i| ≤ 3*phaseK*s.p (-3100) := by
  apply (est.mean i).trans
  rw [mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith [phaseK_ge])
  have h₁ := (ht.left hd.sq).up (j:=-3100)
  linarith only [(le_abs_self _).trans hd.abs,(le_abs_self _).trans h₁.abs,
    (le_abs_self _).trans (he.up (j:=-3100)).abs]

theorem scale_cross (ht : s.O 750 h) (hd : s.O (-3100) ‖d‖) (he : s.O (-6300) ε)
    (est : Estimates phaseK h ε d x μ) (i j : Fin 3) :
    |μ.expect (fun z => stepShape x z i * stepShape x z j) -
      ((if i=j then 2/3 else 0)-2/9)*h| ≤ 3*phaseK*s.p 375 := by
  have hr : √h ≤ s.p 375 := by
    rw [sqrt_le_iff]
    exact ⟨(s.pp _).le, by rw [sq,s.product]; exact (le_abs_self _).trans ht.abs⟩
  apply (est.cross i j).trans
  rw [mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith [phaseK_ge])
  have h₁ := (ht.sq.left hd).up (j:=375)
  have h₂ := (ht.sq.left he).up (j:=375)
  linarith only [hr,(le_abs_self _).trans h₁.abs,(le_abs_self _).trans h₂.abs]

theorem linear_mean (ht : s.O 750 h) (hd : s.O (-3100) ‖d‖) (he : s.O (-6300) ε)
    (est : Estimates phaseK h ε d x μ) (hy : 3/4*dot y y ≤ s.p 6400) :
    s.O 101 (μ.expect (fun z => 3/2*dot y (stepShape x z)) - 3*h*dot y d) := by
  have hv (i : Fin 3) : |y i * (μ.expect (fun z => stepShape x z i) - 2*h*d i)| ≤
      6*phaseK*s.p 100 := by
    rw [abs_mul]
    apply (mul_le_mul ((coord_le y i).trans (radius_norm hy)) (scale_mean ht hd he est i)
      (abs_nonneg _) (mul_nonneg (by norm_num) (s.pp 3200).le)).trans
    rw [← show s.p 3200 * s.p (-3100) = s.p 100 from s.product _ _]
    exact le_of_eq (by ring)
  apply B.of_abs
  simp only [dot,Law.expect_mul,Law.expect_add,abs_le]
  constructor <;> unfold phaseK at hv <;> linarith only [abs_le.mp (hv 0),
    abs_le.mp (hv 1),abs_le.mp (hv 2),(show 10^40*s.p 100 ≤ s.p 101 from s.grow _),s.pp 100]

theorem quadratic_mean (ht : s.O 750 h) (hd : s.O (-3100) ‖d‖) (he : s.O (-6300) ε)
    (est : Estimates phaseK h ε d x μ) :
    s.O 376 (μ.expect (fun z => 3/4*dot (stepShape x z) (stepShape x z))-h) := by
  have hv (i : Fin 3) := abs_le.mp (scale_cross ht hd he est i i)
  simp only [ite_true,phaseK] at hv
  apply B.of_abs
  simp only [dot,Law.expect_mul,Law.expect_add,abs_le]
  constructor <;> linarith only [hv 0,hv 1,hv 2,(show 10^40*s.p 375 ≤ s.p 376 from s.grow _),s.pp 375]

end RingEst
end BorderRank.Tripod.Capped.Heat
