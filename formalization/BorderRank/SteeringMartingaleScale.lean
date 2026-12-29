import BorderRank.SteeringMartingaleTransfer

/-! # Uniformity of the five bounds over the whole construction -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Move
open Real

def constant (P L D A : ℝ) :=
  (1+D) + (2*L+2*(1+D)) +
  (6*P*(A+1) + 2*(2*A+1 + 12*P*(L+1+D)) + 24*P*(2*L+3*(1+D))) +
  144*P^2*(8*(3*L+4*L^2+D)) + A

theorem constant_nonneg {P D A L : ℝ} (hp : 0 ≤ P) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hl : 0 ≤ L) : 0 ≤ constant P L D A := by
  unfold constant
  positivity

theorem estimate_scale {P D A L ε h J r : ℝ}
    (hp : 0 ≤ P) (hd : 0 ≤ D) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (he : 0 ≤ ε) (he' : ε ≤ A+1) (hh : 0 ≤ h) (hh' : h ≤ L*r^4)
    (hj : 0 ≤ J) (hj' : J ≤ A+1) (hr : 1 ≤ r) :
    Phase.Control (constant P L D A) r ε
      (estimate P D (A/r^2+ε) (1/r^2) h (r^2) J hp hd
        (by positivity) (by positivity) hh (sq_nonneg _) hj) := by
  have hr' := zero_lt_one.trans_le hr
  have h₂ := one_le_pow₀ hr (n := 2)
  have h₄ := one_le_pow₀ hr (n := 4)
  have h₈ := one_le_pow₀ hr (n := 8)
  let U := 2*L+2*(1+D)
  let T := 6*P*(A+1) + 2*(2*A+1 + 12*P*(L+1+D)) + 24*P*(2*L+3*(1+D))
  let K := 144*P^2*(8*(3*L+4*L^2+D))
  have hu : 0 ≤ U := by unfold U; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  let C := constant P L D A
  have hc : C = (1+D)+U+T+K+A := rfl
  have hub : 2*h+2*(1+D) ≤ U*r^4 := by
    unfold U
    linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+D by positivity)]
  constructor
  · change 1+D ≤ C
    linarith
  · exact hub.trans (mul_le_mul_of_nonneg_right (show U ≤ C by linarith) (by positivity))
  · have h₁ : A/r^2+ε ≤ 2*A+1 := by linarith [div_le_self ha h₂]
    have h₂' : h*(1/r^2)^2 + 1/r^2*(1+D) ≤ L+1+D := by
      have h₀ : h*(1/r^2)^2 ≤ L := by field_simp; simpa only [mul_comm] using hh'
      have h₃ : 1/r^2*(1+D) ≤ 1+D :=
        mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h₂)
      linarith
    have h₃ : (2*h + 2*(1+D))/r^2 + r^2*(1+D) ≤ (2*L+3*(1+D))*r^2 := by
      have h' : (2*h+2*(1+D))/r^2 ≤ U*r^2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hub]
      unfold U at h'
      linarith
    have h₄' : 6*P*J + 2*(A/r^2+ε+12*P*(h*(1/r^2)^2+1/r^2*(1+D))) ≤
        (6*P*(A+1) + 2*(2*A+1 + 12*P*(L+1+D)))*r^2 := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) h₂)
      linarith only [mul_le_mul_of_nonneg_left hj' hp,h₁,mul_le_mul_of_nonneg_left h₂' hp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show T ≤ C by linarith) (sq_nonneg r))
    simp only [estimate]
    unfold T
    linarith only [h₄',mul_le_mul_of_nonneg_left h₃ hp]
  · have h₁ : h ≤ L*r^8 :=
      hh'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (show 4 ≤ 8 by decide)) hl)
    apply le_trans _ (mul_le_mul_of_nonneg_right (show K ≤ C by linarith)
      (show 0 ≤ r^8 by positivity))
    unfold K
    simp only [estimate]
    have hv : 3*h+4*h^2+D ≤ (3*L+4*L^2+D)*r^8 := by
      linarith only [h₁,pow_le_pow_left₀ hh hh' 2,mul_le_mul_of_nonneg_left h₈ hd]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg P)]
  · exact add_le_add (div_le_div_of_nonneg_right (show A ≤ C by linarith) (sq_nonneg r)) le_rfl

theorem phase_bias {a δ q r : ℝ} {x : Phase} (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hr : 0 < r) (hrq : r ≤ q)
    (h : Phase.shape (q^5) (Phase.weight a δ q) x ≤ 1) (i : Fin 3) :
    |Phase.bias (q^5) x i| ≤ 1/r^2 := by
  have hq := hr.trans_le hrq
  rw [Phase.bias,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*q^5)]
  apply le_trans (div_le_div_of_nonneg_right (Phase.shape_whole ha hd hq h i) (by positivity))
  field_simp
  linarith [pow_le_pow_left₀ hr.le hrq 2,sq_nonneg q]

end BorderRank.Steering.Move
