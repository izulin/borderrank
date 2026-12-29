import BorderRank.SteeringPool

/-!
Rounding in the transition. The same debit on the logarithm of a wire
and the mass of a child pays for raw wire division, the Farey rounding
and conversion to integer wire lengths.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real
variable {D P W p j J u w : ℕ} {B μ ν r x y : ℝ}

def debit (D : ℕ) := 100 / (D:ℝ)^24

theorem discount {b t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 2*b ≤ t) :
    exp (-t) ≤ 1-b := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
  have h := add_one_le_exp t
  have hp : 0 ≤ 1-b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp)
  nlinarith [mul_le_mul_of_nonneg_right hb ht]

theorem debit_bounds (hd : 10 ≤ D) :
    0 ≤ debit D ∧ debit D ≤ 1 ∧ 5 / ((D:ℝ)^30) ≤ debit D / 10 ∧
    4*(D:ℝ)^6 / ((D:ℝ)^30) ≤ debit D / 10 := by
  have hD : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hD' : 1 ≤ (D:ℝ) := by linarith
  have hD0 : 0 < (D:ℝ) := by linarith
  have hi : (100:ℝ) ≤ (D:ℝ)^24 := le_trans
    (show (100:ℝ) ≤ (D:ℝ)^2 by nlinarith)
    (pow_le_pow_right₀ hD' (by decide))
  unfold debit
  refine ⟨by positivity,(div_le_one (by positivity)).mpr hi,?_,?_⟩
  · have := pow_le_pow_right₀ hD' (by decide : 24 ≤ 30)
    field_simp
    linarith [one_le_pow₀ (n:=6) hD']
  · field_simp
    norm_num

theorem sharp_floor (h : 1 ≤ P) (hP : P ≤ W) (hw : x ≤ W+1) :
    (1-1/(P:ℝ))*x ≤ W := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast h
  have hpw : (P:ℝ) ≤ W := by exact_mod_cast hP
  have h₁ : 0 ≤ 1-1/(P:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp)
  apply (mul_le_mul_of_nonneg_left hw h₁).trans
  field_simp
  linarith

theorem multiplier {q e g : ℝ} (h : 0 ≤ e) (hu : e ≤ 1)
    (hq : 0 ≤ q) (h₁ : q ≤ e/10) (h₂ : 5*q ≤ e/10)
    (hμ : 0 < μ) (hν : 0 < ν) (hδ : |ν-μ| ≤ e/10*μ)
    (hg : 0 ≤ g) :
    exp (-e)*g/μ ≤ (1-5*q)*((1-q)*((1-q)*g))/ν := by
  have h₃ : exp (-e) ≤ 1-e/2 := discount h hu (by linarith)
  have h₄ : exp (-e)*(1+e/10) ≤ 1-3*e/10 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1+e/10),h,sq_nonneg e]
  have h₅ : 1-3*e/10 ≤ (1-5*q)*((1-q)*(1-q)) := by
    have hm : 1-2*q ≤ (1-q)*(1-q) := by nlinarith
    nlinarith only [h₁,h₂,hq,sq_nonneg q,
      mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1-5*q)]
  have h₆ : ν ≤ (1+e/10)*μ := by linarith [(abs_le.mp hδ).2]
  rw [div_le_div_iff₀ hμ hν]
  calc
    _ ≤ exp (-e)*g*((1+e/10)*μ) := mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ = exp (-e)*(1+e/10)*(g*μ) := by ring
    _ ≤ (1-5*q)*((1-q)*(1-q))*(g*μ) :=
      mul_le_mul_of_nonneg_right (h₄.trans h₅) (by positivity)
    _ = _ := by ring

theorem Yield.rate (h : Yield (D^30) J u μ ν j w) (hd : 10 ≤ D)
    (hl : (1:ℝ) ≤ 4*(D:ℝ)^6*μ) :
    |ν-μ| ≤ debit D/10*μ ∧
    J*(exp (-(debit D))*μ) - (D:ℝ)^60 ≤ j := by
  have hD : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hp : 0 < μ := by
    by_contra! hm
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(D:ℝ)^6) hm
    linarith
  obtain ⟨he,hu,_,ht⟩ := debit_bounds hd
  have hδ : |ν-μ| ≤ debit D/10*μ := by
    apply h.close.trans
    rw [Nat.cast_pow]
    calc
      _ ≤ (4*(D:ℝ)^6*μ)/(D:ℝ)^30 := div_le_div_of_nonneg_right hl (by positivity)
      _ = (4*(D:ℝ)^6/(D:ℝ)^30)*μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hp.le
  have h₁ := discount (b:=debit D/10) he hu (by linarith)
  have h₂ : exp (-(debit D))*μ ≤ ν := by
    linarith [(abs_le.mp hδ).1,mul_le_mul_of_nonneg_right h₁ hp.le]
  have hc := h.copies
  rw [Nat.cast_pow,← pow_mul] at hc
  exact ⟨hδ,(sub_le_sub (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg J)) le_rfl).trans hc⟩

theorem Yield.growth (h : Yield (D^30) J (u*(W/(p+1))) μ ν j w) (hd : 10 ≤ D)
    (hl : (1:ℝ) ≤ 4*(D:ℝ)^6*μ) (hv : (D^30)^3 ≤ W/(p+1))
    (hx : ⌊exp x⌋₊ ≤ W)
    (hy : exp y ≤ exp (-(debit D))*((u:ℝ)*exp x/((p:ℝ)+1))/μ) :
    ⌊exp y⌋₊ ≤ w := by
  have hP : 1 ≤ D^30 := Nat.one_le_pow _ _ (by omega)
  have hw : D^30 ≤ W/(p+1) := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hv
  have hW : D^30 ≤ W := hw.trans (Nat.div_le_self _ _)
  let q := 1/((D:ℝ)^30)
  have hD : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hp : 0 < μ := by
    by_contra! hm
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(D:ℝ)^6) hm
    linarith
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨he,hu,h₅,_⟩ := debit_bounds hd
  have h₅' : 5*q ≤ debit D/10 := by rw [show 5*q = 5/((D:ℝ)^30) by unfold q;ring];exact h₅
  have h₁ : q ≤ debit D/10 := by linarith
  have hi : 0 ≤ 1-q := by linarith
  have hx' : exp x ≤ (W:ℝ)+1 := by
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add_left (by exact_mod_cast hx) _)
  have hfloor : (1-q)*exp x ≤ W := by
    have ht := sharp_floor hP hW hx'
    rw [Nat.cast_pow] at ht
    exact ht
  have hraw : (W:ℝ)/((p:ℝ)+1) ≤ ((W/(p+1):ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=W) (by omega : 0 < p+1)).le
  have hr : (1-q)*((W:ℝ)/((p:ℝ)+1)) ≤ ((W/(p+1):ℕ):ℝ) := by
    have ht := sharp_floor hP hw hraw
    rw [Nat.cast_pow] at ht
    exact ht
  have hr' : (1-q)*((1-q)*((u:ℝ)*exp x/((p:ℝ)+1))) ≤ (u:ℝ)*((W/(p+1):ℕ):ℝ) := by
    calc
      _ = (u:ℝ)*((1-q)*(((1-q)*exp x)/((p:ℝ)+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfloor (by positivity)) hi).trans hr)
        (by positivity)
  have hw' := h.length
  rw [Nat.cast_pow,Nat.cast_mul,← mul_div_assoc,
    show 5/(D:ℝ)^30 = 5*q by unfold q;ring] at hw'
  have hm := multiplier he hu hq h₁ h₅' hp h.pos (h.rate hd hl).1
    (by positivity : 0 ≤ (u:ℝ)*exp x/((p:ℝ)+1))
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact (Nat.floor_le (exp_pos _).le).trans (hy.trans (hm.trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by linarith))
      h.pos.le).trans hw')))

end BorderRank.Steering
