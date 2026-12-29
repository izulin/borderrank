import BorderRank.SteeringMartingaleDiscrepancy

/-!
# Phase moments from split lists

A list of balanced halvings contributes at most twice the sum of
inverse mesh counts to the discrepancy budget, plus twice the bias
size for the initial balancing halving. All constants below depend
only on the compact shape parameters and the total mesh budget.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Move
open Real Finset

theorem fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

theorem norm_fourth (v : Triple) : ‖v‖^4 ≤ ∑ i, (v i)^4 := by
  have hex : ∃ i, ‖v‖ ≤ |v i| := by
    by_contra! h
    have h₁ : ‖v‖ ≤ max |v 0| (max |v 1| |v 2|) := by
      apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl|rfl|rfl
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    exact (not_lt.mpr h₁) (max_lt (h 0) (max_lt (h 1) (h 2)))
  obtain ⟨i,hi⟩ := hex
  have h := pow_le_pow_left₀ (norm_nonneg _) hi 4
  rw [Even.pow_abs (by decide : Even 4)] at h
  exact h.trans (single_le_sum (f := fun j => (v j)^4) (fun _ _ => by positivity) (mem_univ i))

theorem proxy_fourth (as : List Move) (x : Position) :
    (proxy as x).expect (fun u => ‖u.M‖^4) ≤ 3*(3*duration as + 4*duration as^2) := by
  apply le_trans ((proxy as x).mono (fun u => norm_fourth u.M))
  rw [Law.expect_sum]
  have h (i : Fin 3) : (proxy as x).expect (fun u => u.M i^4) ≤
      3*duration as + 4*duration as^2 := by
    simpa [proxy] using (moment_walk as ⟨x,0⟩ i).2
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

def deviationBound (z : Triple) (L E : ℝ) :=
  normProj z ^ 4 *
    (8*(8*((4*(L+2))^4 + 4^4*(3*(3*L+4*L^2))) + 2048^4*exp (2*(2*E+2))))

theorem deviationBound_nonneg (z : Triple) {L : ℝ} (hL : 0 ≤ L) (E : ℝ) :
    0 ≤ deviationBound z L E := by unfold deviationBound; positivity

variable {z : Triple} {L E ε r s t : ℝ} {as : List Move} {x : Position}

theorem deviation_fourth
    (hp : ∀ i, 0 < z i) (ht : total z = 1) (hs : 0 < s)
    (hh : duration as = s-t) (hL : 0 ≤ L) (hu : duration as ≤ L*r^4)
    (he : ε ≤ E) (hr : 1 ≤ r) (hd : ‖bias z s x‖ ≤ 1/r^2)
    (h : Reliable (z+bias z s x) as (2*ε+2/r^2)) :
    (proxy as x).expect (fun u => ‖deviation z s t x u‖^4) ≤ deviationBound z L E := by
  have hr' := zero_lt_one.trans_le hr
  have h₂ := one_le_pow₀ hr (n := 2)
  have h₄ := one_le_pow₀ hr (n := 4)
  have h₁ : (proxy as x).expect (fun u => ‖discrepancy z s t x u‖^4) ≤
      2048^4*exp (2*(2*E+2)) := by
    have h' := h.at_start (x := x) rfl hh
    exact (h'.mono (g := fun u => ‖discrepancy z s t x u‖) (fun _ => le_rfl)
      (show 2*ε+2/r^2 ≤ 2*E+2 by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) h₂])).fourth
        (fun _ => norm_nonneg _)
  have hM : (4/r^2)^4 * (proxy as x).expect (fun u => ‖u.M‖^4) ≤
      4^4*(3*(3*L+4*L^2)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (proxy_fourth as x) (by positivity))
    field_simp
    linarith only [pow_le_pow_left₀ (duration_nonneg as) hu 2,
      hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (show 4 ≤ 8 by decide)) hL)]
  have h₃ : 4*(1/r^2)*((s-t)*(1/r^2)+2) ≤ 4*(L+2) := by
    rw [← hh]
    field_simp
    linarith only [hu,pow_le_pow_right₀ hr (show 2 ≤ 4 by decide)]
  have hall : (proxy as x).All (fun u => total u.M = 0) :=
    walk_centered _ _ (by simp [total])
  apply le_trans (Law.mono_on hall (g := fun u => normProj z^4 *
    (8*(8*((4*(L+2))^4+(4/r^2)^4*‖u.M‖^4)+‖discrepancy z s t x u‖^4))) (fun u hu' => by
      have hu'' := deviation_le hp ht hs (show t ≤ s by linarith [duration_nonneg as]) hu' hd
      have h₀ : ‖deviation z s t x u‖ ≤ normProj z *
          (4*(L+2)+4/r^2*‖u.M‖+‖discrepancy z s t x u‖) := by
        apply hu''.trans
        apply mul_le_mul_of_nonneg_left _ (normProj_nonneg _)
        apply add_le_add _ le_rfl
        convert add_le_add h₃ (le_refl (4/r^2*‖u.M‖)) using 1
        ring
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h₀ 4)
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (fourth_add _ _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add _ le_rfl
      rw [← mul_pow]
      exact fourth_add _ _))
  simp only [Law.expect_mul,Law.expect_add,Law.expect_const]
  unfold deviationBound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) (by norm_num)) h₁)
    (by norm_num)) (by positivity)

def residualScale (z : Triple) := 3072*‖prices z‖

def residualBound (z : Triple) (L E : ℝ) :=
  3*‖prices z‖*(1024+4*(3+deviationBound z L E)) + (1+residualScale z)*E

theorem residualScale_nonneg (z : Triple) : 0 ≤ residualScale z := by
  unfold residualScale
  positivity

theorem residualBound_nonneg (z : Triple) {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) :
    0 ≤ residualBound z L E := by
  have h₁ := deviationBound_nonneg z hL E
  have h₂ := residualScale_nonneg z
  unfold residualBound
  positivity

theorem residual_mean
    (hp : ∀ i, 0 < z i) (ht : total z = 1) (hs : 0 < s)
    (hh : duration as = s-t) (hL : 0 ≤ L) (hu : duration as ≤ L*r^4)
    (hE : 0 ≤ E) (he : ε ≤ E) (hr : 1 ≤ r) (hd : ‖bias z s x‖ ≤ 1/r^2)
    (h : Reliable (z+bias z s x) as (2*ε+2/r^2)) :
    (observed (prices z) (coordinate z) as x).expect
      (fun y => |Phase.residual (prices z) s t (start z x) y|) ≤
      residualBound z L E/r^2 + residualScale z*ε := by
  have h₁ := (h.at_start (x := x) rfl hh).1
  have h₂ := deviation_fourth hp ht hs hh hL hu he hr hd h
  have h₃ : (proxy as x).expect (fun u => ‖deviation z s t x u‖) ≤ 1+deviationBound z L E := by
    apply le_trans ((proxy as x).mono
      (g := fun u => 1+‖deviation z s t x u‖^4) (fun u => by
        by_cases ha : 1 ≤ ‖deviation z s t x u‖
        · exact le_add_of_nonneg_of_le zero_le_one (le_self_pow₀ ha (by decide))
        · exact le_add_of_le_of_nonneg (le_of_not_ge ha) (by positivity)))
    rw [Law.expect_add,Law.expect_const]
    exact add_le_add le_rfl h₂
  have hall : (proxy as x).All (fun u => total u.M = 0) := walk_centered _ _ (by simp [total])
  rw [observed_eq]
  apply le_trans (Law.mono_on hall (fun u hu' => residual_le (t := t) hp ht hu' hd))
  simp only [Law.expect_mul,Law.expect_add,Law.expect_const]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) (by positivity : 0 ≤ 4*(1/r^2))))
    (by positivity : 0 ≤ 3*‖prices z‖))
  have h₄ : 0 ≤ (1+residualScale z)*E/r^2 := by
    have := residualScale_nonneg z
    positivity
  unfold residualBound residualScale at *
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

def phaseConstant (z : Triple) (L E : ℝ) :=
  constant ‖prices z‖ L (deviationBound z L E) (residualBound z L E)

/-- The actual conditional law of the finite split list satisfies all
the estimates used by the favorable path theorem. -/
theorem actual_moments {q : ℝ}
    (hp : ∀ i, 0 < z i) (ht : total z = 1) (hp' : ∀ i, 0 ≤ prices z i)
    (hL : 0 ≤ L) (hstep : Phase.Step L q r)
    (hh : duration as = q^5-r^5) (hε : 0 ≤ ε) (he : ε ≤ E) (hm : meshCost as ≤ ε)
    (hd : ‖bias z (q^5) x‖ ≤ 1/r^2)
    (h : Reliable (z+bias z (q^5) x) as (2*ε+2/r^2)) :
    ∃ b : Phase.Bounds, Phase.Control (phaseConstant z L E) r (residualScale z*ε) b ∧
      Phase.Moments (prices z) (q^5) (r^5) (start z x)
        (observed (prices z) (coordinate z) as x) b := by
  have hr := hstep.pos
  have hq := hr.trans_le hstep.mono
  have hs : 0 < q^5 := by positivity
  have hu : duration as ≤ L*r^4 := hh.le.trans hstep.right
  have hE := hε.trans he
  have h₁ := deviation_fourth hp ht hs hh hL hu he hstep.lower hd h
  have h₂ := residual_mean hp ht hs hh hL hu hE he hstep.lower hd h
  have hs₀ := residualScale_nonneg z
  have hD := deviationBound_nonneg z hL E
  have hR := residualBound_nonneg z hL hE
  have h₃ : (1+residualScale z)*E ≤ residualBound z L E := by
    unfold residualBound
    exact le_add_of_nonneg_left (by positivity)
  have h₄ : residualScale z*ε ≤ residualBound z L E+1 := by
    linarith [mul_le_mul_of_nonneg_left he hs₀]
  have h₅ : meshCost as ≤ residualBound z L E+1 := by
    linarith [mul_nonneg hs₀ hE]
  refine ⟨_,estimate_scale (norm_nonneg _) hD hR hL (mul_nonneg hs₀ hε) h₄
    (duration_nonneg as) hu (mesh_nonneg as) h₅ hstep.lower,?_⟩
  apply transfer (by positivity : 0 < r^2)
    (fun i => ⟨hp' i, (le_abs_self _).trans (coord_le _ _)⟩)
    hD (by positivity) (fun i => (coord_le _ i).trans hd) hh _ h₂
  intro i
  apply le_trans _ h₁
  apply Law.mono
  intro u
  rw [← Even.pow_abs (by decide : Even 4)]
  exact pow_le_pow_left₀ (abs_nonneg _) (coord_le (deviation z (q^5) (r^5) x u) i) _

end BorderRank.Steering.Move
