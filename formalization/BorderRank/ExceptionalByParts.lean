import BorderRank.ExceptionalFisher

/-! # The exact integration-by-parts identity for a Gaussian mixture -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {b : Bool} {f g f' g' : Fn}

theorem Partial.zero (h : Partial b f g) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x) = 0 := by
  cases b
  · refine (integral_prod _ hg).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with y hy hz
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => h x y) hz hy
  refine (integral_prod_symm _ hg).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae] with y hy hz
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => h x y) hz hy

theorem Nice.byInt (h : Nice f) (i : Integrable g) :
    Integrable (fun x => g x*f x) := by
  obtain ⟨C,e⟩ := h.2
  exact i.mul_bdd h.1.aestronglyMeasurable
    (ae_of_all _ fun x => show ‖f x‖ ≤ C by rw [norm_eq_abs]; exact e _)

def jet (b : Bool) (s : ℝ) (p : Pt) (f f' f'' : Fn) (x : Pt) :=
  G2 b s p x*f x + 2*G1 b s p x*f' x + G s p x*f'' x

theorem int_jet (b : Bool) (hs : 0 < s) (p : Pt) {f'' : Fn}
    (h : Nice f) (h' : Nice f') (h'' : Nice f'') :
    Integrable (jet b s p f f' f'') :=
  ((h.byInt (G2_int b hs p)).add (h'.byInt ((G1_int b hs p).const_mul 2))).add
    (h''.byInt (G_int hs p))

theorem ibp (hs : 0 < s) (p : Pt) {f'' : Fn}
    (h : Nice f) (h' : Nice f') (h'' : Nice f'')
    (hc : 0 < c) (hp : ∀ x, c ≤ f x) (d : Partial b f f') (e : Partial b f' f'') :
    H s p (J f f') = H s p f'' -
      ∫ x, jet b s p f f' f'' x * log (f x) := by
  let g := G s p
  let g' := G1 b s p
  let g'' := G2 b s p
  let U (x : Pt) := (g' x*f x + g x*f' x)*log (f x) - g x*f' x
  let W (x : Pt) := jet b s p f f' f'' x * log (f x)
  let V (x : Pt) := W x + g x*J f f' x - g x*f'' x
  have hd : Partial b U V := by
    intro x y
    have h₁ : HasDerivAt (fun r => g (pair b r y)) (g' (pair b x y)) x :=
      G_deriv b hs p x y
    have h₂ : HasDerivAt (fun r => g' (pair b r y)) (g'' (pair b x y)) x :=
      G1_deriv b hs p x y
    have hx := hc.trans_le (hp (pair b x y))
    have he := (((h₂.mul (d x y)).add (h₁.mul (e x y))).mul ((d x y).log hx.ne')).sub
      (h₁.mul (e x y))
    convert he using 1
    simp only [V,W,jet,J,g,g',g'',Pi.add_apply,Pi.mul_apply]
    field_simp
    ring
  have lg : Nice (fun x => log (f x)) := h.log hc hp
  have hi : Integrable U :=
    (lg.byInt ((h.byInt (G1_int b hs p)).add (h'.int hs p))).sub (h'.int hs p)
  have hw : Integrable W := lg.byInt (int_jet b hs p h h' h'')
  have hj : Integrable (fun x => g x*J f f' x) := (h.J h' hc hp).int hs p
  have hu : Integrable (fun x => W x + g x*J f f' x) := hw.add hj
  have ha := hd.zero hi (hu.sub (h''.int hs p))
  unfold V at ha
  rw [integral_sub hu (h''.int hs p),integral_add hw hj] at ha
  unfold W g at ha
  unfold H
  linarith only [ha]

end BorderRank.Exceptional.Gauss
