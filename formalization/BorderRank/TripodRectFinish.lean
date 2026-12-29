import BorderRank.TripodRectFrame

/-! A terminal unbiased continuation for any normalized shape. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

variable {μ : Law Position}

def reach (g : Direction) (B₀ d : ℝ) := 100*phaseK g.c*B₀*d

theorem finish_error (big : phaseK g.c ≤ M) (hm : 400 ≤ M) (hn : 2 ≤ n) (hn' : n ≤ M)
    (hest : Estimates g.z (phaseK g.c) (duration n) (slack M n) 0 x μ) :
    μ.expect (fun y => stepPrice g.z (duration n) x y ^ 2) ≤ 1 ∧
    μ.expect (fun y => ‖stepShape g.z x y‖^2) ≤ 9*phaseK g.c*duration n := by
  have hm' : 1 ≤ M := by omega
  have ht := time_bounds hn hn'
  have he := slack_bound hm' hn'
  have hk : 0 ≤ phaseK g.c := by linarith [(phaseK_ge g)]
  have h₀ : 0 ≤ duration n := by linarith
  have h₁ : duration n*slack M n ≤ 1 := by
    have hM : (1:ℝ) ≤ M := by exact_mod_cast hm'
    apply (mul_le_mul ht.2 he (slack_nonneg _ _) (by positivity)).trans
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (le_self_pow₀ hM (by decide))
  have h₂ : √(duration n) ≤ duration n := by
    nlinarith only [sq_sqrt h₀,one_le_sqrt.mpr ht.1]
  constructor
  · have p : μ.expect (fun y => stepPrice g.z (duration n) x y ^ 2) ≤ (phaseK g.c)*slack M n := by
      simpa [dot] using hest.square
    apply (p.trans (mul_le_mul_of_nonneg_left he hk)).trans
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (big.trans (le_self_pow₀ (by exact_mod_cast hm') (by decide)))
  · have h₃ (i : Fin 3) : μ.expect (fun y => (stepShape g.z x y i)^2) ≤ 3*phaseK g.c*duration n := by
      have t := hest.cross i i
      simp only [ite_true,norm_zero,mul_zero,add_zero,← sq] at t
      have h₄ : √(duration n) + duration n^2 * slack M n ≤ 2*duration n := by
        linarith only [h₂,mul_le_mul_of_nonneg_right h₁ h₀]
      have h₅ : 2*g.z i-2*g.z i*g.z i ≤ 1 := by linarith [g.upper i,sq_nonneg (g.z i)]
      linarith only [abs_le.mp t,mul_le_mul_of_nonneg_left h₄ hk,mul_le_mul_of_nonneg_right h₅ h₀,
        mul_le_mul_of_nonneg_right (phaseK_ge g) h₀,h₀]
    apply (μ.mono (fun y => norm_square_bound (stepShape g.z x y))).trans
    rw [Law.expect_sum,Fin.sum_univ_three]
    linarith only [h₃ 0,h₃ 1,h₃ 2]

/-- The payoff is allowed to be negative on discarded leaves. This keeps
the continuation a single quadratic function of the two displacements. -/
theorem finish_half (s : Contact K h) (big : phaseK g.c ≤ M) {cap : Triple} {A : Size} {P : ℝ}
    (hb : 4 ≤ B₀) (hd : 1 ≤ d)
    (hp : 0 ≤ P) (hm : 400 ≤ M) (hn : 2 ≤ n) (hn' : n ≤ M)
    (hl : duration n ≤ 2*B₀*d^2)
    (hest : Estimates g.z (phaseK g.c) (duration n) (slack M n) 0 x μ)
    (ok : ∀ y, ‖stepShape g.z x y‖ ≤ reach g B₀ d → |stepPrice g.z (duration n) x y| ≤ 2 →
      Stop.Yield s cap 0 A y P) :
    ∃ f : Position → ℝ, (∀ y, Stop.Yield s cap 0 A y (f y)) ∧ P/2 ≤ μ.expect f := by
  let R := reach g B₀ d
  have hr : 0 < R := by
    unfold R reach
    have : 0 < phaseK g.c := by linarith [(phaseK_ge g)]
    have : 0 < B₀ := by linarith
    have : 0 < d := by linarith
    positivity
  let f := fun y => P*(1-(stepPrice g.z (duration n) x y)^2/4-‖stepShape g.z x y‖^2/R^2)
  refine ⟨f,?_,?_⟩
  · intro y
    by_cases hy : 0 < f y
    · have hv := pos_of_mul_pos_right hy hp
      have hs : ‖stepShape g.z x y‖ ≤ R := by
        have he : ‖stepShape g.z x y‖^2/R^2 < 1 := by
          linarith only [hv,sq_nonneg (stepPrice g.z (duration n) x y)]
        have := (div_lt_one (by positivity)).mp he
        nlinarith
      have hq : |stepPrice g.z (duration n) x y| ≤ 2 := by
        nlinarith only [hv,show 0 ≤ ‖stepShape g.z x y‖^2/R^2 by positivity,
          sq_abs (stepPrice g.z (duration n) x y)]
      apply Stop.Yield.weaken (ok y hs hq)
      exact (mul_le_of_le_one_right hp (by
        linarith only [sq_nonneg (stepPrice g.z (duration n) x y),show 0 ≤ ‖stepShape g.z x y‖^2/R^2 by positivity]))
    · exact (Stop.miss s cap 0 A y).weaken (not_lt.mp hy)
  · obtain ⟨h₁,h₂⟩ := finish_error big hm hn hn' hest
    have hk : 1 ≤ (phaseK g.c)*B₀ := one_le_mul_of_one_le_of_one_le (phaseK_ge g) (by linarith)
    have hr' : 9*phaseK g.c*duration n ≤ R^2/4 := by
      have h₃ := mul_le_mul_of_nonneg_right hk (sq_nonneg d)
      have h₄ := mul_le_mul_of_nonneg_left hk (show 0 ≤ (phaseK g.c)*B₀*d^2 by linarith [sq_nonneg d])
      unfold R reach
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ phaseK g.c by linarith [(phaseK_ge g)]),
        h₄,h₃,sq_nonneg d]
    have h₅ : μ.expect (fun y => ‖stepShape g.z x y‖^2)/R^2 ≤ 1/4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold f
    rw [Law.expect_mul,Law.expect_sub,Law.expect_sub,Law.expect_const,
      Law.expect_div,Law.expect_div,← mul_one_div P]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₅]) hp

end BorderRank.Tripod.Capped.Rect
