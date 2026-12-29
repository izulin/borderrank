import BorderRank.ExceptionalReflection

/-! # The trace-free angular comparison after heat averaging -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {b : Bool} {x y m : Pt} {f g g' : Fn}

theorem symmetrize (f : Fn) (m : Pt) (h : Integrable f)
    (e : ∀ x : Pt, 0 ≤ f (x+m)+f (-x+m)+f (x.swap+m)+f (-x.swap+m)) :
    0 ≤ ∫ x, f x := by
  let : (volume : Measure Pt).IsAddRightInvariant := by
    change (volume.prod volume : Measure (ℝ × ℝ)).IsAddRightInvariant
    infer_instance
  let : (volume : Measure Pt).IsNegInvariant := by
    change (volume.prod volume : Measure (ℝ × ℝ)).IsNegInvariant
    infer_instance
  let g (x : Pt) := f (x+m)+f (-x+m)
  have h₁ := h.comp_add_right m
  have h₂ := h₁.comp_neg
  have hi : Integrable g := h₁.add h₂
  have hj : Integrable (fun x : Pt => g x.swap) := hi.swap
  have h₃ : (∫ x : Pt, g x.swap) = ∫ x, g x :=
    Measure.measurePreserving_swap.integral_comp
      (MeasurableEquiv.prodComm (α:=ℝ) (β:=ℝ)).measurableEmbedding g
  have u : 0 ≤ ∫ x, g x+g x.swap := by
    apply integral_nonneg
    intro x
    change 0 ≤ g x + g x.swap
    unfold g
    linarith only [e x]
  rw [integral_add hi hj,h₃] at u
  unfold g at u
  rw [integral_add h₁ h₂,integral_neg_eq_self (fun x => f (x+m)),
    integral_add_right_eq_self] at u
  linarith only [u]

theorem reflect_G (s : ℝ) (m x : Pt) :
    G s m (-x+m) = G s m (x+m) ∧ G s m (x.swap+m) = G s m (x+m) := by
  simp [G,bell,base,mul_comm]

theorem angular (u : Mix I) (ht : 0 ≤ t) (hs : 0 < s) (hm : m.2 = 0) :
    (∫ x, G2 false s m x * log (u.raw t x)) ≤
      ∫ x, G2 true s m x * log (u.raw t x) := by
  have l := (u.nice ht).log u.pos (u.floor ht)
  have h (b : Bool) := l.byInt (G2_int b hs m)
  rw [← sub_nonneg,← integral_sub (h true) (h false)]
  apply symmetrize _ m ((h true).sub (h false))
  intro x
  have w := mul_nonneg (div_pos (G_pos hs m (x+m)) (sq_pos_of_pos hs)).le
    (reflect_sign u ht hm x)
  simp only [reflect] at w
  simp only [Pi.sub_apply,G2,drift,dx,X,Bool.false_eq_true,ite_false,ite_true,Prod.fst_add,
    Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_swap,Prod.snd_swap,
    (reflect_G s m x).1,(reflect_G s m x).2,(reflect_G s m x.swap).1]
  convert w using 1
  ring

theorem Partial.unique (d : Partial b f g) (e : Partial b f g') : g = g' := by
  funext x
  have eq := (d (X b x) (X (!b) x)).unique (e (X b x) (X (!b) x))
  simpa only [pair_X] using eq

theorem jet_rule (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q : Pt) :
    jet b s p (G t q) (G1 b t q) (G2 b t q) = fun x =>
      G (s+t) p q * G2 b (time s t) (join s t p q) x := by
  have hh := ((G_deriv b hs p).mul (G_deriv b ht q))
  have gg := (G_deriv b (time_pos hs ht) (join s t p q)).scale (G (s+t) p q)
  simp_rw [G_product hs ht] at hh
  have e := hh.unique gg
  have h₁ := (((G1_deriv b hs p).mul (G_deriv b ht q)).add
    ((G_deriv b hs p).mul (G1_deriv b ht q)))
  have h₂ := (G1_deriv b (time_pos hs ht) (join s t p q)).scale (G (s+t) p q)
  rw [← e] at h₂
  have h₄ := h₁.unique h₂
  rw [← h₄]
  funext x
  unfold jet
  ring

end BorderRank.Exceptional.Gauss
