import BorderRank.AuxiliaryExist

/-! Total inward movement of an ordinary receiver, including later levels. -/
noncomputable section
namespace BorderRank.Tripod
open Real
set_option autoImplicit false
def room (h : Arms) (D : ℝ) (j : ℕ) := 2048 * gamma h (lengthAt h.sigma D j) / 2047

theorem room_succ (h : Arms) (D : ℝ) (j : ℕ) :
    room h D (j+1) = gamma h (lengthAt h.sigma D j) / 2047 := by
  have e : lengthAt h.sigma D (j+1) = 2^22 * lengthAt h.sigma D j := by
    unfold lengthAt
    rw [pow_succ']; ring
  unfold room gamma
  rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show h.sigma * (2^22 * (lengthAt h.sigma D j:ℝ)) =
      2048^2 * (h.sigma * (lengthAt h.sigma D j:ℝ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2048)]
  ring

theorem room_bound (h : Arms) {D : ℝ} (hd : 1 ≤ D) (j : ℕ) :
    16384 * D ≤ √(h.sigma*lengthAt h.sigma D j) := by
  have t : firstLength h.sigma D ≤ lengthAt h.sigma D j :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have u := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr t) h.sigma_pos.le
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 16384*D)]
  exact Real.sqrt_le_sqrt (by linarith [(initial_length h hd).1])

theorem room_zero (h : Arms) {D : ℝ} (hd : 1 ≤ D) :
    room h D 0 ≤ 0.0001/D := by
  have a := room_bound h hd 0
  have b : 0 < D := by linarith
  have c : 0 < √(h.sigma*lengthAt h.sigma D 0) := by linarith
  unfold room gamma
  field_simp
  linarith

theorem scale_bounds (h : Arms) {D : ℝ} (hd : 1 ≤ D) (j : ℕ) :
    let l := lengthAt h.sigma D j
    0 < gamma h l ∧ gamma h l ≤ 0.0001 ∧ (l:ℝ)*h.sigma*gamma h l^2 = 1 := by
  dsimp only
  have a := room_bound h hd j
  have w : 1 ≤ √(h.sigma*lengthAt h.sigma D j) := by linarith
  obtain ⟨b,_,c⟩ := gamma_sq h (Real.one_le_sqrt.mp w)
  refine ⟨b,?_,by rwa [mul_comm _ h.sigma]⟩
  unfold gamma
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

end BorderRank.Tripod
