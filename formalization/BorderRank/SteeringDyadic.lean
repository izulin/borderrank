import BorderRank.SteeringScales

/-! The simultaneous copy and wire bounds in Lemma E.4. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Resize
universe u

theorem shrink (F : Type u) [Field F] [Infinite F] {R H K M N V : ℕ}
    (hr : 2^200 ≤ R) {Λ : ℝ} (lo : 2 ≤ Λ) (hi : Λ ≤ 4)
    (h : near R H ((R:ℝ)^200)) (k : near R K (Λ*(R:ℝ)^230))
    (h' : near R M (((R:ℝ)/2)^200))
    (k' : near R N (Λ*((R:ℝ)/2)^230)) (hv : R^150 ≤ V) (J : ℕ) :
    ∃ j w : ℕ, (J:ℝ)*2^400*(1-14/(R:ℝ)^2)-(R:ℝ)^100 ≤ j ∧
      (1-5/(R:ℝ)^2)*V*2^30 ≤ w ∧
      Deg (copies J (wired V (aux F H K))) (copies j (wired w (aux F M N))) := by
  have hr' : 32 ≤ R := (show 32 ≤ (2:ℕ)^200 by decide).trans hr
  have hm : 2^30 ≤ R := (Nat.pow_le_pow_right (by decide) (by decide : 30 ≤ 200)).trans hr
  have h₁ : near R (((2^200:ℕ):ℝ)*M) ((R:ℝ)^200) := by
    unfold near at *
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [div_pow] at h'
    constructor
    · rw [mul_comm ((2:ℝ)^200)]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2^200)).mp
      rw [mul_div_assoc]; exact h'.1
    · rw [mul_comm ((2:ℝ)^200)]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2^200)).mp
      rw [mul_div_assoc]; exact h'.2
  have h₂ : near R (((2^200:ℕ):ℝ)*((2^30:ℕ):ℝ)*N) (Λ*(R:ℝ)^230) := by
    unfold near at *
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [← pow_add,show 200+30=230 by decide]
    rw [div_pow] at k'
    constructor
    · rw [mul_comm ((2:ℝ)^230)]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2^230)).mp
      rw [mul_div_assoc,mul_div_assoc]; exact k'.1
    · rw [mul_comm ((2:ℝ)^230)]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2^230)).mp
      rw [mul_div_assoc,mul_div_assoc]; exact k'.2
  have ok := dimensions hr' (by positivity : 0 < (2:ℕ)^200) hr hm lo hi h k h₁ h₂ hv
  obtain ⟨t,v,g,s,a,b⟩ := Farey.shrink_tree (by omega : 10 ≤ R)
  obtain ⟨j,w,c,d,e⟩ := ok.harvest F J v g s a (by simp only [Nat.cast_pow]; exact b)
  refine ⟨j,w,?_,?_,e⟩
  · simp only [Nat.cast_pow,Nat.cast_ofNat] at c
    rw [← pow_mul,← pow_mul] at c
    exact c
  · simp only [Nat.cast_pow,Nat.cast_ofNat] at d
    exact d

end BorderRank.Steering
