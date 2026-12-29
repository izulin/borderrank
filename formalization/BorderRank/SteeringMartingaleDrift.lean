import BorderRank.SteeringMartingaleRound

/-! # Stability of the phase charge under gain rounding -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Real Phase Finset

theorem coordinate_shift (z : Triple) (u v : Position) :
    ‖coordinate z u-coordinate z v‖ ≤ normProj z*‖u.gain-v.gain‖ + 2 := by
  rw [coordinate,coordinate,sub_sub_sub_cancel_right,add_sub_add_comm,← proj_sub]
  apply le_trans (norm_add_le _ _)
  exact add_le_add (proj_le _ _) ((norm_sub_le _ _).trans (by
    linarith only [Move.unit_le u.out,Move.unit_le v.out]))

theorem coordinate_close (z : Triple) {u v : Position} {e : ℝ} (h : Close e u v) :
    ‖coordinate z u-coordinate z v‖ ≤ normProj z*e := by
  rw [coordinate,coordinate,h.1,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,← proj_sub]
  exact (proj_le _ _).trans (mul_le_mul_of_nonneg_left h.2 (normProj_nonneg _))

theorem quad_diff (p x y : Triple) :
    |quad p x-quad p y| ≤ 12*‖p‖*(‖x‖+‖y‖)*‖x-y‖ := by
  have he : gain (x-y) (x+y) = side x - side y := by
    funext i
    simp only [gain,side,Pi.sub_apply,Pi.add_apply]
    ring
  rw [quad_neg_price,quad_neg_price,show -dot p (side x) - -dot p (side y) = -(dot p (side x)-dot p (side y)) by ring,abs_neg,← dot_sub,← he]
  apply le_trans (dot_le _ _)
  apply le_trans (mul_le_mul_of_nonneg_left (gain_le _ _) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le x y)
    (show 0 ≤ ‖p‖*‖x-y‖ by positivity)]

theorem shape_diff {t w A : ℝ} (ht : 0 < t)
    (hw : 0 ≤ w) (hw' : w ≤ 2*t)
    (x y : Phase) (hx : ‖x.y‖ ≤ A*t) (hy : ‖y.y‖ ≤ A*t) :
    shape t w x ≤ shape t w y + 12*A*‖x.y-y.y‖ := by
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) ht
  have hi (i : Fin 3) : w*(x.y i/t)^2 ≤ w*(y.y i/t)^2 + 4*A*‖x.y-y.y‖ := by
    have h₁ : |x.y i+y.y i| ≤ 2*A*t := by
      apply le_trans (abs_add_le _ _)
      linarith only [(coord_le x.y i).trans hx,(coord_le y.y i).trans hy]
    have h₂ : |x.y i-y.y i| ≤ ‖x.y-y.y‖ := coord_le (x.y-y.y) i
    have h₃ : (x.y i)^2-(y.y i)^2 ≤ ‖x.y-y.y‖*(2*A*t) := by
      rw [sq_sub_sq]
      apply le_trans (le_abs_self _)
      rw [abs_mul,mul_comm]
      exact mul_le_mul h₂ h₁ (abs_nonneg _) (norm_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hw
    field_simp
    linarith only [h₄,mul_le_mul_of_nonneg_right hw'
      (show 0 ≤ ‖x.y-y.y‖*(2*A*t) by positivity)]
  simp only [shape,Fin.sum_univ_three]
  linarith only [hi 0,hi 1,hi 2]

theorem clip_diff (u v : ℝ) : clip u ≤ clip v + 2*|u-v| := by
  by_cases h : 1 ≤ v^2
  · rw [clip,clip,min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · have hh : clip v = v^2 := min_eq_right (le_of_not_ge h)
    rw [hh]
    simpa only [add_sub_cancel] using clip_shift v (u-v)

def roundingConstant (z : Triple) (A : ℝ) :=
  12*A*normProj z + 2*(3*‖prices z‖ + 6*‖prices z‖*A*normProj z)

theorem charge_shift {t w e A B : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hw : 0 ≤ w) (hw' : w ≤ 2*t) {u v : Position} (h : Close e u v)
    (z : Triple) (L : ℝ) (hu : ‖coordinate z u‖ ≤ A*t) (hv : ‖coordinate z v‖ ≤ A*t) :
    charge (prices z) L B t w (Move.start z u) ≤
      charge (prices z) L B t w (Move.start z v) + roundingConstant z A*e := by
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hu) ht
  have hd := coordinate_close z h
  have hs := shape_diff ht hw hw' (Move.start z u) (Move.start z v) hu hv
  have hs' : shape t w (Move.start z u) ≤ shape t w (Move.start z v) + 12*A*normProj z*e := by
    rw [mul_assoc (12*A)]
    exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))
  let p := prices z
  have hq : |potential p (coordinate z u) t - potential p (coordinate z v) t| ≤
      6*‖p‖*A*normProj z*e := by
    rw [potential,potential,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*t),
      div_le_iff₀ (by positivity)]
    apply le_trans (quad_diff _ _ _)
    have h₁ := mul_le_mul (add_le_add hu hv) hd (norm_nonneg _)
      (by positivity : 0 ≤ A*t + A*t)
    linarith only [mul_le_mul_of_nonneg_left h₁ (norm_nonneg p)]
  have hp : |dot p u.gain-dot p v.gain| ≤ 3*‖p‖*e := by
    rw [← dot_sub]
    exact (dot_le _ _).trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
  let f := fun x => error p L t (Move.start z x)/B
  have he : |f u-f v| ≤ 3*‖p‖*e + 6*‖p‖*A*normProj z*e := by
    unfold f
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hB)]
    apply le_trans (div_le_self (abs_nonneg _) hB)
    rw [error,error,sub_sub_sub_comm,sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans (add_le_add hp hq)
  change shape _ _ _ + clip (f u) ≤ shape _ _ _ + clip (f v) + _
  unfold roundingConstant
  unfold p at he
  linarith only [hs',clip_diff (f u) (f v),he]

def gainCap (z : Triple) (E : ℝ) := 4+normProj z*(2+E)

def allowance (z : Triple) (E : ℝ) := roundingConstant z (gainCap z E)

theorem allowance_nonneg (z : Triple) {E : ℝ} (he : 0 ≤ E) : 0 ≤ allowance z E := by
  have hn := normProj_nonneg z
  unfold allowance roundingConstant gainCap
  positivity

theorem gain_cap {s t E : ℝ} (ht : 1 ≤ t) (hs : s ≤ 2*t) (he : 0 ≤ E)
    {u v : Position} {z : Triple} (h : ‖coordinate z u‖ ≤ s)
    (hv : ‖v.gain-u.gain‖ ≤ 2*(s-t)+E) :
    ‖coordinate z v‖ ≤ gainCap z E*t := by
  have h₁ : 2*(s-t)+E ≤ (2+E)*t := by nlinarith
  apply le_trans (norm_le_norm_sub_add (coordinate z v) (coordinate z u))
  apply le_trans (add_le_add (coordinate_shift z v u) h)
  unfold gainCap
  linarith only [mul_le_mul_of_nonneg_left (hv.trans h₁) (normProj_nonneg z),hs,ht]

theorem weight_bound {a δ r : ℝ} (ha : 0 ≤ a) (hd : δ ≤ 1) (hr : 1 ≤ r) :
    weight a δ r ≤ 2*r^5 := by
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨hl,hu⟩ := extra_bounds ha (show 0 ≤ r^5 by positivity)
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hd hl,hu,
    pow_le_pow_right₀ hr (show 4 ≤ 5 by decide)]

theorem rounded_phase {L E q r a δ B : ℝ} {u : Position}
    {z : Triple} {as : Lists} {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) {j : ℕ}
    (h : Phase.Step L q r) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h₁ : ‖coordinate z u‖ ≤ q^5)
    (h₂ : Move.duration as.flatten = q^5-r^5)
    (hE : 0 ≤ E) (he : roundCost d j as ≤ E) (T : ℝ) :
    (evolve (roundedKernel d) j as u).expect
      (fun x => charge (prices z) T B (r^5) (weight a δ r) (Move.start z x)) ≤
      (Move.observed (prices z) (coordinate z) as.flatten u).expect
        (charge (prices z) T B (r^5) (weight a δ r)) + allowance z E * roundCost d j as := by
  unfold Move.observed
  rw [Law.expect_map,← Law.expect_const (Move.run as.flatten u) (allowance z E*_),← Law.expect_add]
  apply evolve_compare hd j as (e := 0) ⟨rfl,by simp⟩
  intro x y hc hy
  rw [h₂] at hy
  rw [zero_add] at hc
  have hx := (norm_sub_le_norm_sub_add_norm_sub x.gain y.gain u.gain).trans
    (add_le_add (hc.2.trans he) hy)
  have ht := one_le_pow₀ h.lower (n := 5)
  exact charge_shift (pow_pos h.pos 5) hB (weight_pos ha hδ h.pos).le
    (weight_bound ha hδ' h.lower) hc z T
    (gain_cap ht h.ratio hE h₁ (by linarith only [hx]))
    (gain_cap ht h.ratio hE h₁ (by linarith only [hy,hE]))

theorem phase_step {L E a δ B : ℝ} {S : Schedule} {z : Triple} {x : Position}
    {d ε ℓ r : ℕ → ℝ} {j : ℕ} (hd : ∀ j, 0 < d j) (hK : S.K = roundedKernel d)
    (hL : 0 ≤ L) (h : Phase.Step L (r j) (r (j+1))) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hp : ∀ i, 0 < z i) (ht : total z = 1) (hp' : ∀ i, 0 ≤ prices z i)
    (hx : check z r B a δ j x)
    (h₂ : Move.duration (S.plan j x).flatten = (r j)^5-(r (j+1))^5)
    (hε : 0 ≤ ε j) (he : ε j ≤ E)
    (hm : Move.meshCost (S.plan j x).flatten ≤ ε j)
    (hs : Move.Reliable (z+Move.bias z (r j^5) x) (S.plan j x).flatten
      (2*ε j+2/(r (j+1))^2))
    (hround : roundCost d (S.first j) (S.plan j x) ≤ ℓ j) (hℓ : ℓ j ≤ ε j) :
    PhaseStep S z r (fun j => Move.residualScale z * ε j)
      (fun j => allowance z E * ℓ j) B a δ (Move.phaseConstant z L E) j x := by
  have hq := h.pos.trans_le h.mono
  have hE := hε.trans he
  have hshape : ‖coordinate z x‖ ≤ r j^5 := by
    apply le_trans _ (pow_le_pow_right₀ (h.lower.trans h.mono) (show 3 ≤ 5 by decide))
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r j^3)).mpr
    exact fun i => shape_whole ha hδ hq hx.1 i
  have hb : ‖Move.bias z (r j^5) x‖ ≤ 1/(r (j+1))^2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => Move.phase_bias ha hδ h.pos h.mono hx.1 i)
  obtain ⟨b,hb',hb''⟩ := Move.actual_moments hp ht hp' hL h h₂ hε he hm hb hs
  refine ⟨_,b,hb',hb'',?_⟩
  rw [hK]
  apply le_trans (rounded_phase hd h hB ha hδ hδ' hshape h₂ hE (hround.trans (hℓ.trans he)) (r 0^5))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hround (allowance_nonneg z hE))

end BorderRank.Steering.GoodPath
