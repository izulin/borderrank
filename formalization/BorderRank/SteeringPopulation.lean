import BorderRank.SteeringGrow

/-! Three auxiliary conversions, then lengthening once. This recovers
2^2200 in polynomial length and pays the 2^-1000 factor in copies. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Resize
universe u
variable {F : Type u} [Field F] {a v w : Sizes} {H K M N J i j l R : ℕ}
    {o : Fin 3} {Λ : ℝ}

theorem convert_deck {A B C D E G : Tensor F}
    (x : Deg (copies J A) (copies i D)) (y : Deg (copies i B) (copies j E))
    (z : Deg (copies j C) (copies l G)) :
    Deg (copies J (deck A B C)) (copies l (deck D E G)) := by
  apply (carry_right _ x).trans
  apply carry
  exact (carry_right _ (carry_cycle (carry_cycle y))).trans (carry E.cycle.cycle (carry_cycle z))

theorem loss_three {a d j x y z : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d) (hu : 14*d ≤ 1)
    (hj : 0 ≤ j) {e : ℝ} (he : 0 ≤ e)
    (h₁ : j*a*(1-14*d)-e ≤ x)
    (h₂ : x*a*(1-14*d)-e ≤ y)
    (h₃ : y*a*(1-14*d)-e ≤ z) :
    j*a^3*(1-42*d)-3*a^2*e ≤ z := by
  have ha' : 0 < a := by linarith
  let b := a*(1-14*d)
  have hb : 0 ≤ b := mul_nonneg ha'.le (by linarith)
  have hba : b ≤ a := mul_le_of_le_one_right ha'.le (by linarith)
  have h₂' := mul_le_mul_of_nonneg_right h₁ hb
  have h₃' := mul_le_mul_of_nonneg_right h₂ hb
  have h₁' := mul_le_mul_of_nonneg_right h₂' hb
  have h₄ : 1-42*d ≤ (1-14*d)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ 3-14*d by linarith)]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ j*a^3)
  have h₆ : b^2+b+1 ≤ 3*a^2 := by
    nlinarith only [pow_le_pow_left₀ hb hba 2,hba,ha,
      mul_nonneg (sub_nonneg.mpr ha) ha'.le]
  have h₇ := mul_le_mul_of_nonneg_right h₆ he
  unfold b at h₁' h₃' h₇
  linarith only [h₁',h₃',h₅,h₇,h₃]

theorem pay {t v a b e : ℝ} (ha : 3 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e)
    (h : (t*a^3-3*a^2*e)/(a^3*b) ≤ v+1) : t/b-2*e ≤ v := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h₁ : 3*a^2*e/(a^3*b) ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    have h₂ : 3 ≤ a*b := ha.trans (le_mul_of_one_le_right ha'.le hb)
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a^2*e by positivity)]
  rw [sub_div,show t*a^3/(a^3*b) = t/b by field_simp] at h
  linarith

theorem population {j₁ j₂ j₃ : ℕ} (hr : 2^200 ≤ R)
    (x : (J:ℝ)*2^400*(1-14/(R:ℝ)^2)-(R:ℝ)^100 ≤ j₁)
    (y : (j₁:ℝ)*2^400*(1-14/(R:ℝ)^2)-(R:ℝ)^100 ≤ j₂)
    (z : (j₂:ℝ)*2^400*(1-14/(R:ℝ)^2)-(R:ℝ)^100 ≤ j₃) :
    (J:ℝ)*(1-42/(R:ℝ)^2)/2^1000-2*(R:ℝ)^100 ≤ ((j₃/(2^2200):ℕ):ℝ) := by
  have hp : 4 ≤ (R:ℝ) := by exact_mod_cast (show 4 ≤ R by omega)
  have hu : 14*(1/(R:ℝ)^2) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have x' := loss_three (a:=(2:ℝ)^400) (d:=1/(R:ℝ)^2)
    (x:=j₁) (y:=j₂) (z:=j₃)
    (one_le_pow₀ (by norm_num)) (by positivity) hu (Nat.cast_nonneg J) (e:=(R:ℝ)^100) (by positivity)
      (by rw [mul_one_div];exact x) (by rw [mul_one_div];exact y) (by rw [mul_one_div];exact z)
  rw [mul_one_div] at x'
  have hv : ((j₃:ℝ)/2^2200) ≤ ((j₃/(2^2200):ℕ):ℝ)+1 := by
    have hd := Nat.lt_div_mul_add (a:=j₃) (by positivity : 0 < (2:ℕ)^2200)
    rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast hd.le
  have h₁ : (1:ℝ) ≤ (R:ℝ)^100 := one_le_pow₀ (by linarith)
  have h₂ := (div_le_div_of_nonneg_right x' (show (0:ℝ) ≤ 2^2200 by positivity)).trans hv
  apply pay (a:=2^400) _ (one_le_pow₀ (by norm_num)) h₁
  · rw [show ((2:ℝ)^400)^3*2^1000=2^2200 by rw [← pow_mul,← pow_add],
        mul_right_comm _ _ (((2:ℝ)^400)^3)]
    exact h₂
  · exact le_trans (show (3:ℝ) ≤ 2^2 by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by decide))

theorem new_scale (F : Type u) [Field F] [Infinite F] (hr : 2^200 ≤ R)
    (lo : 2 ≤ Λ) (hi : Λ ≤ 4)
    (h : near R H ((R:ℝ)^200)) (k : near R K (Λ*(R:ℝ)^230))
    (h' : near R M (((R:ℝ)/2)^200))
    (k' : near R N (Λ*((R:ℝ)/2)^230)) (hw : ∀ i, R^150 ≤ w i)
    (hs : Slack a v o M N (2^2200)) (J : ℕ) :
    ∃ (j : ℕ) (u : Sizes), (J:ℝ)*(1-42/(R:ℝ)^2)/2^1000-2*(R:ℝ)^100 ≤ j ∧
      (∀ i, (1-5/(R:ℝ)^2)*w i*2^30 ≤ u i) ∧
      Deg (copies J (station F a w o H K)) (copies j (station F v u o (M-2*2^2200) N)) := by
  obtain ⟨j₁,v₁,x,h₁,g₁⟩ := shrink F hr lo hi h k h' k' (hw 0) J
  obtain ⟨j₂,v₂,y,h₂,g₂⟩ := shrink F hr lo hi h k h' k' (hw 1) j₁
  obtain ⟨j₃,v₃,z,h₃,g₃⟩ := shrink F hr lo hi h k h' k' (hw 2) j₂
  let u : Sizes := fun i => if i=0 then v₁ else if i=1 then v₂ else v₃
  refine ⟨_,u,population hr x y z,?_,?_⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  exact (carry (poly F a o) (convert_deck g₁ g₂ g₃)).trans
    (recover_length F (by positivity) u hs j₃)

end BorderRank.Steering
