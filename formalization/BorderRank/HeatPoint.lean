import BorderRank.HeatMoments
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {b T r L c w : ℝ}

namespace Window
variable (z : Window s b T r)
include z

theorem star : s.O 100 ((b+r)*T⁻¹) :=
  ((B.pwr s 6400).left z.short).eq (by rw [z.rad])

theorem radialParam :
    Param s (T⁻¹+(b+r)⁻¹) 2 a 1 r T⁻¹ (b+r)⁻¹ := by
  have l := (inv_pos.mpr z.tp).le
  have u := (inv_pos.mpr z.rp).le
  exact ⟨(B.self l).inflate (le_add_of_nonneg_right u),
    (B.self u).inflate (le_add_of_nonneg_left l),
    z.short.add z.other,B.scalar _,B.scalar _ (by norm_num [Heat.a,δ]),B.scalar _,z.rsmall⟩

theorem coefficient_small (ht : b ≤ T) :
    s.O 1 (coeff b * decay T) := by
  have g := coeff_pos z.bp
  have l := dec_pos z.tp
  exact B.of_pos (by positivity)
    ((coeff_high z.bp ht).trans (by rw [first];linarith [s.big]))

theorem pay :
    s.B (W b T r) 110
       (|-(coeff b)*((b+r)*decay (b+r)*G T r/T)| * (T⁻¹+(b+r)⁻¹)) := by
  have f : s.O 1 (coeff b*decay (b+r)) :=
    B.of_pos (mul_pos (coeff_pos z.bp) (dec_pos z.rp)).le ((coeff_high z.bp
      (le_add_of_nonneg_right z.pos)).trans (by rw [first];linarith [s.big]))
  have d := G_pos z.tp r
  have e := coeff_pos z.bp
  have p := z.rp
  have t := z.tp
  have m := dec_pos p
  have l : s.B (W b T r) 0 (G T r/T) :=
    (B.self (by positivity)).inflate (g_le z.bp z.tp r)
  have y := (f.left (z.star.sum (B.scalar 1))).left l
  apply (y.up).eq
  rw [neg_mul,abs_neg,abs_of_pos (by positivity)]
  field_simp

theorem g (h : Kick s L c w) :
    Jet.Models s (W b T r) (gJet T r) (G (T-w) (r+(L+c))) L c w := by
  obtain ⟨pt,pr⟩ := z.after h
  have a := G_pos z.tp r
  have e := z.tp
  rw [← profileG _ (b+r+(L+c)),ratio_change z.tp pt z.rp pr (Or.inr ⟨rfl,rfl⟩),
    profileG]
  apply Jet.single_model (z.params (by norm_num) (by norm_num)) h
  rw [abs_of_pos a,← div_eq_mul_inv]
  exact ((B.self (by positivity)).inflate (g_le z.bp z.tp r)).up

theorem hot (h : Kick s L c w) :
    Jet.Models s (W b T r) ((hJet T r).mul (coeff b))
      (coeff b * (decay (T-w)*H (T-w) (r+(L+c)))) L c w := by
  obtain ⟨pt,pr⟩ := z.after h
  rw [← profileH pt (b+r+(L+c)),ratio_change z.tp pt z.rp pr (Or.inr ⟨rfl,rfl⟩),
    profileH z.tp,← mul_assoc]
  have d := dec_pos z.tp
  have f := H_pos z.tp r
  have p := coeff_pos z.bp
  have t := z.tp
  have g := G_pos z.tp r
  unfold hJet
  rw [show ∀ (x : Jet) (a b : ℝ), (x.mul a).mul b = x.mul (b*a) by
    intro x a b; simp [Jet.mul,mul_assoc]]
  apply Jet.single_model (z.params (by norm_num [δ]) (by norm_num)) h
  rw [abs_of_pos (by positivity),← div_eq_mul_inv]
  exact ((B.self (by positivity)).inflate
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left g.le) t.le)).up

theorem small (h : Kick s L c w) :
    Jet.Models s (W b T r) ((dJet T r).mul (-(coeff b)*A))
      ((-(coeff b)*A) * (decay (T-w)*G (T-w) (r+(L+c)))) L c w := by
  obtain ⟨pt,pr⟩ := z.after h
  rw [← profileD pt (b+r+(L+c)),ratio_change z.tp pt z.rp pr (Or.inr ⟨rfl,rfl⟩),
    profileD z.tp,← mul_assoc]
  unfold dJet
  rw [show ∀ (x : Jet) (a b : ℝ), (x.mul a).mul b = x.mul (b*a) by
    intro x a b; simp [Jet.mul,mul_assoc]]
  apply Jet.single_model (z.params (by norm_num [δ]) (by norm_num)) h
  have d := dec_pos z.tp
  have f := G_pos z.tp r
  have p := coeff_pos z.bp
  have t := z.tp
  have a := Apos
  have l : s.B (W b T r) 0 (G T r/T) :=
    (B.self (by positivity)).inflate (g_le z.bp z.tp r)
  have k : s.O 1 A := B.scalar _ (by rw [abs_of_pos a];linarith [Amax])
  apply ((((z.coefficient_small z.regular).left k).left l).up).eq
  rw [neg_mul,neg_mul,abs_neg,abs_of_pos (by positivity)]
  ring

theorem correction (h : Kick s L c w) :
    Jet.Models s (W b T r) ((pJet (b+r) T r).mul (-coeff b))
      (-coeff b*((b+(r+(L+c)))*decay (b+(r+(L+c)))*G (T-w) (r+(L+c))/(T-w))) L c w := by
  obtain ⟨pt,pr⟩ := z.after h
  rw [← add_assoc b r,← profileP pr,ratio_change z.tp pt z.rp pr (Or.inl rfl),
    profileP z.rp,← mul_assoc (-coeff b)]
  unfold pJet
  rw [show ∀ (x : Jet) (a b : ℝ), (x.mul a).mul b = x.mul (b*a) by
    intro x a b; simp [Jet.mul,mul_assoc]]
  exact Jet.single_model z.radialParam h z.pay

theorem e (h : Kick s L c w) :
    Jet.Models s (3*W b T r) ((eJet b T r).mul (coeff b))
      (coeff b * E b (T-w) (r+(L+c))) L c w := by
  have eq : (eJet b T r).mul (coeff b) =
      (((hJet T r).mul (coeff b)).plus ((dJet T r).mul (-(coeff b)*A))).plus
        ((pJet (b+r) T r).mul (-coeff b)) := by
    simp [eJet,Jet.plus,Jet.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [eq,show 3*W b T r = W b T r+W b T r+W b T r by ring]
  convert ((z.hot h).plus (z.small h)).plus (z.correction h) using 1
  unfold E
  ring

end Window
end BorderRank.Tripod.Capped.Heat
