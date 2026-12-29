import BorderRank.AvailableUnsorted

/-! The transition paragraph between Theorems 4.4 and 4.5. -/
noncomputable section
namespace BorderRank.Manuscript
open Real Tripod.Capped.Rect Steering Density
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

def t (N : ℕ) (β : ℝ) := (β-1/2)*√(logSize N)

theorem transition_formula {β : ℝ} {N : ℕ} (hβ : 0 < β) (h : β ≤ 1) (hN : 1 < N) :
    (price 1 1 β - 2) * logSize N = max (t N β) 0 ^ 2 / β := by
  have pl : 0 < logSize N := div_pos (log_pos (by exact_mod_cast hN)) (log_pos (by norm_num))
  rw [price_sorted zero_lt_one zero_lt_one hβ h h]
  split
  next e =>
    rw [max_eq_left (show 0 ≤ t N β from mul_nonneg (by linarith) (sqrt_nonneg _)),
      t,mul_pow,sq_sqrt pl.le,Tripod.curve]
    field_simp
    ring
  next e =>
    rw [max_eq_right (show t N β ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (sqrt_nonneg _))]
    norm_num

theorem transition_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K],
      ∀ (N : ℕ) (β : ℝ), 1 < N → 0 < β → β ≤ 1 →
        (borderRank (mm K N ⌈(N:ℝ)^β⌉₊ N):ℝ) ≤
          C * (N:ℝ)^(price 1 1 β) * (1 + max (t N β) 0) := by
  obtain ⟨C,p,b⟩ := rect_log.{u} Frame.Shape.threshold 1 le_rfl
  refine ⟨2*C,by positivity,?_⟩
  intro K _ N β hN hβ hb
  have hn : 0 < (N:ℝ) := by positivity
  have hx : 0 < log N := log_pos (by exact_mod_cast hN)
  have hs : log N * β ≤ log N := mul_le_of_le_one_right hx.le hb
  have u := b (F:=AlgebraicClosure K) (log N) (log N) _ (by positivity) hs hs (by simp) (by simp)
  have eq : (if log N*log N < log N*β*(log N+log N)
      then Tripod.curve (log N) (log N) (log N*β) else log N + log N) = log N * price 1 1 β := by
    rw [price_sorted zero_lt_one zero_lt_one hβ hb hb]
    have st : (log N*log N < log N*β*(log N+log N)) ↔ 1*1 < β*(1+1) := by
      rw [show log N*log N = log N^2 * (1*1) by ring,
        show log N*β*(log N+log N) = log N^2 * (β*(1+1)) by ring,
        mul_lt_mul_iff_right₀ (sq_pos_of_pos hx)]
    rw [if_congr st rfl rfl]
    split
    · rw [Tracking.curve_formula hx hβ,
        show Tripod.curve 1 1 β = Tracking.omega β by unfold Tripod.curve Tracking.omega;field_simp;ring]
    ring
  have hw : exp (log N * β) = (N:ℝ)^β := (rpow_def_of_pos hn _).symm
  have he : exp (log N * price 1 1 β) = (N:ℝ)^(price 1 1 β) := (rpow_def_of_pos hn _).symm
  simp only [eq,Edge.shapeRank,exp_log hn,Nat.ceil_natCast,he,hw] at u
  rw [borderRank_mm,← br_one,rotate_eq _ 1 N N ⌈(N:ℝ)^β⌉₊,br_one]
  apply u.trans
  rw [mul_assoc (2:ℝ) C, mul_assoc (2:ℝ),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ps : 0 ≤ max (t N β) 0 := le_max_right _ _
  have hl : log N = logSize N * log 2 := (div_mul_cancel₀ _ (log_pos
    (by norm_num : (1:ℝ) < 2)).ne').symm
  have e : log N * price 1 1 β - (log N + log N) =
      max (t N β) 0 ^ 2 / β * log 2 := by
    rw [← transition_formula hβ hb hN]
    linear_combination (price 1 1 β - 2)*hl
  have b : log N * price 1 1 β - (log N + log N) ≤ (2*max (t N β) 0)^2 := by
    rw [e]
    by_cases h : 1/2 ≤ β
    · rw [div_mul_eq_mul_div,div_le_iff₀ hβ]
      linarith only [mul_le_mul_of_nonneg_left (show log 2 ≤ 4*β by linarith [Clock.logtwo.2])
        (sq_nonneg (max (t N β) 0))]
    rw [max_eq_right (show t N β ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (sqrt_nonneg _))]
    simp
  linarith only [sqrt_le_iff.mpr ⟨by positivity,b⟩]

end BorderRank.Manuscript
