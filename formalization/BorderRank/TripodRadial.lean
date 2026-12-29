import BorderRank.TripodRadialCore

/-! Projecting the verified three-coordinate bounds to the radial estimates
used by the heat-kernel test. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Finset Real Steering GoodPath Scale
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace RingEst
variable {s : Scale} {k h ε : ℝ} {y d : Triple}
  {x : Position} {μ : Law Position}

theorem linear_sq (y X : Triple) : linear y X ^2 =
    9/4 * ∑ i, ∑ j, (y i*y j)*(X i*X j) := by
  simp only [linear,dot,Fin.sum_univ_three]
  ring

theorem projected_sq (hy : total y = 0) (h : ℝ) :
    2*h*radius y =
    9/4 * ∑ i, ∑ j, (y i*y j)*(((if i=j then 2/3 else 0)-2/9)*h) := by
  norm_num [radius,dot,Fin.sum_univ_three]
  unfold total at hy
  linear_combination (h/2)*(y 0+y 1+y 2)*hy

theorem linear_second (ht : s.O 750 h) (hd : s.O (-3100) ‖d‖) (he : s.O (-6300) ε)
    (est : Estimates phaseK h ε d x μ) (hy : radius y ≤ s.p 6400) (hz : total y = 0) :
    s.O 6790 (μ.expect (fun z => linear y (stepShape x z)^2) - 2*h*radius y) := by
  have hv (i j : Fin 3) : |y i*y j| ≤ 4*s.p 6400 := by
    rw [abs_mul]
    have b (i : Fin 3) := (coord_le _ i).trans (radius_norm hy)
    apply (mul_le_mul (b i) (b j) (abs_nonneg _)
      (mul_nonneg (by norm_num) (s.pp _).le)).trans
    rw [← show s.p 3200 * s.p 3200 = s.p 6400 from s.product _ _]
    exact le_of_eq (by ring)
  let e := fun i j =>
    μ.expect (fun z => stepShape x z i*stepShape x z j)-((if i=j then 2/3 else 0)-2/9)*h
  have h₁ (i j : Fin 3) : |(y i*y j)*e i j| ≤ 12*phaseK*s.p 6775 := by
    rw [abs_mul]
    apply (mul_le_mul (hv i j) (scale_cross ht hd he est i j)
      (abs_nonneg _) (mul_nonneg (by norm_num) (s.pp _).le)).trans
    rw [← show s.p 6400 * s.p 375 = s.p 6775 from s.product _ _]
    exact le_of_eq (by ring)
  have h₂ : |∑ i, ∑ j, (y i*y j)*e i j| ≤ 108*phaseK*s.p 6775 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _ : Fin 3, ∑ _ : Fin 3, 12*phaseK*s.p 6775)
    · exact sum_le_sum (fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => h₁ i j)))
    simp only [Fin.sum_univ_three]; exact le_of_eq (by ring)
  simp only [linear_sq,Law.expect_mul,Law.expect_sum,projected_sq hz]
  rw [← mul_sub,← sum_sub_distrib]
  simp only [← sum_sub_distrib,← mul_sub]
  apply B.of_abs
  rw [abs_mul,abs_of_pos (show (0:ℝ)<9/4 by norm_num)]
  apply (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 9/4)).trans
  unfold phaseK
  linarith only [(show 10^40*s.p 6775 ≤ s.p 6776 from s.grow _),
    s.mono (show (6776:ℤ) ≤ 6790 by decide),s.pp 6775]

theorem price_budget (ht : s.O 750 h) (hy : radius y ≤ s.p 6400)
    (hk : 0 ≤ k) (hk' : s.O (-6300) k) (he : 0 ≤ ε) (he' : ε ≤ k) :
    s.B k 200 (phaseK*(‖(-k/2) • y‖^2 + h^2*‖(-k/2) • y‖^4 + ε)) := by
  let d := (-k/2) • y
  have hd : s.O (-3100) ‖d‖ :=
    B.of_pos (norm_nonneg d) (control_norm hy hk ((le_abs_self k).trans hk'.abs))
  have hd' : ‖d‖ ≤ k*s.p 3200 := by
    unfold d
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hk,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (radius_norm hy) hk]
  have rel : s.B k 3200 ‖d‖ := by
    unfold Scale.B
    rw [abs_of_nonneg (norm_nonneg _),mul_comm]
    exact hd'
  have h₂ : s.B k 100 (‖d‖^2) := by rw [sq];exact rel.right hd
  have h₄ := h₂.right hd.sq
  have h₅ : s.B k (-4600) (h^2*‖d‖^4) := (ht.sq.left h₄).eq (by ring)
  have h₆ : s.B k 0 ε := by simp only [Scale.B,s.zero,one_mul,abs_of_nonneg he,he']
  exact ((B.scalar (s:=s) phaseK (by norm_num [phaseK])).left
    ((h₂.sum h₅).sum h₆)).up

theorem kick_path (ht : s.O 750 h) (hy : radius y ≤ s.p 6400)
    (est : Estimates phaseK h ε d x μ) :
    μ.All (fun z => Kick s (linear y (stepShape x z)) (radius (stepShape x z)) (h+stepPrice h x z)) := by
  apply all_imp est.path
  intro z hz
  have hk := (B.scalar (s:=s) phaseK (by norm_num [phaseK])).left ht
  have hx : s.O 751 ‖stepShape x z‖ := B.of_pos (norm_nonneg _) (hz.1.trans
    ((le_abs_self _).trans hk.abs))
  have hv : s.O 751 (stepPrice h x z) := B.of_abs (hz.2.trans ((le_abs_self _).trans hk.abs))
  have h₁ : s.O 3201 ‖y‖ := B.of_pos (norm_nonneg _) ((radius_norm hy).trans
    (by linarith only [s.pp 3200,show 10^40*s.p 3200 ≤ s.p 3201 from s.grow _]))
  have h₂ {i j : ℤ} {a b : Triple} (ha : s.O i ‖a‖) (hb : s.O j ‖b‖) :
      s.O (1+i+j) (dot a b) := by
    apply (((B.scalar 3).left ha).left hb).dom
    exact (dot_le _ _).trans (le_abs_self _)
  exact ⟨((B.scalar (3/2)).left (h₂ h₁ hx)).up,
    ((B.scalar (3/4)).left (h₂ hx hx)).up,ht.add hv⟩

end RingEst

open RingEst in
theorem radial : Radial := by
  intro s y k h ε x μ hz hy hk hk' h₀ h₁ he he' est
  let d := (-k/2) • y
  have ht : s.O 750 h := B.of_pos ((s.pp _).le.trans h₀) h₁
  have hd : s.O (-3100) ‖d‖ :=
    B.of_pos (norm_nonneg d) (control_norm hy hk ((le_abs_self k).trans hk'.abs))
  have hε : s.O (-6300) ε := B.of_pos he (he'.trans ((le_abs_self _).trans hk'.abs))
  have hb := price_budget ht hy hk hk' he he'
  refine ⟨kick_path ht hy est,?_,?_,linear_second ht hd hε est hy hz,?_,?_⟩
  · apply ((linear_mean ht hd hε est hy).up (j:=400)).eq
    unfold linear radius d
    rw [dot_smul]
    ring
  · exact (quadratic_mean ht hd hε est).up
  · have h : 3/2*h*dot d d = h*k^2*radius y/2 := by
      simp only [d,radius,dot,Pi.smul_apply,smul_eq_mul]
      ring
    rw [← h]
    apply hb.dom
    exact (est.price.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
      (by norm_num [phaseK]))).trans (le_abs_self _)
  · have h (z : Position) : stepPrice h x z - k*linear y (stepShape x z)/2 =
        stepPrice h x z + 3/2*dot d (stepShape x z) := by
      simp only [linear,d,dot,Pi.smul_apply,smul_eq_mul]; ring
    simp only [h]
    apply hb.dom
    rw [abs_of_nonneg (μ.nonneg (fun _ => sq_nonneg _))]
    exact est.square.trans (le_abs_self _)

end BorderRank.Tripod.Capped.Heat
