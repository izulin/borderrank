import BorderRank.TripodProfiles

/-! An unbiased terminal block. Both the shape and the uncorrected
price are controlled on at least half of its leaves. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {B₀ C d B h : ℝ} {J M k n : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}
  {x : Position} {μ : Law Position}

theorem Kept.many (s : Kept B₀ C d J M H S) : 400 ≤ M := by
  have ht := mul_le_mul (show (400:ℝ) ≤ 100*B₀ by linarith [s.base])
    (one_le_pow₀ s.scale (n:=2)) zero_le_one (by linarith [s.base])
  exact_mod_cast (show (400:ℝ) ≤ M by linarith only [ht,s.large])

theorem Kept.finish_length (s : Kept B₀ C d J M H S) {T : ℝ}
    (h₁ : B₀*d^2 ≤ T) (h₂ : T ≤ 2*B₀*d^2) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ M ∧ duration n ≤ T ∧ T ≤ duration n + 1 ∧
      duration n ≤ 2*B₀*d^2 := by
  have ht : 4 ≤ T := by
    linarith only [h₁,mul_le_mul s.base (one_le_pow₀ s.scale (n:=2)) zero_le_one
      (show 0 ≤ B₀ by linarith [s.base])]
  have hp : 0 < log 2 := by linarith [half_lower]
  let n := ⌊T/log 2⌋₊
  have hn : (n:ℝ)*log 2 ≤ T :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have hl : T < (n+1:ℝ)*log 2 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hn' : 2 ≤ n := by
    exact_mod_cast (show (2:ℝ) ≤ n by linarith only [ht,hl, mul_le_mul_of_nonneg_left half_upper (show 0 ≤ (n:ℝ)+1 by positivity)])
  have hm : n ≤ M := by
    exact_mod_cast (show (n:ℝ) ≤ M by linarith only [hn,h₂,s.large,ht, mul_le_mul_of_nonneg_left half_lower (Nat.cast_nonneg (α:=ℝ) n)])
  exact ⟨n,hn',hm,hn,by unfold duration; linarith only [hl,half_upper],hn.trans h₂⟩

theorem time_bounds (hn : 2 ≤ n) (hn' : n ≤ M) : 1 ≤ duration n ∧ duration n ≤ M := by
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n:ℝ) ≤ M := by exact_mod_cast hn'
  unfold duration
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left half_lower (Nat.cast_nonneg (α:=ℝ) n)]
  · exact (mul_le_of_le_one_right (by positivity) half_upper).trans hu

def reach (B₀ d : ℝ) := 100*phaseK*B₀*d

theorem finish_error (hm : 400 ≤ M) (hn : 2 ≤ n) (hn' : n ≤ M)
    (hest : Estimates phaseK (duration n) (slack M n) 0 x μ) :
    μ.expect (fun y => stepPrice (duration n) x y ^ 2) ≤ 1 ∧
    μ.expect (fun y => ‖stepShape x y‖^2) ≤ 9*phaseK*duration n := by
  have hm' : 1 ≤ M := by omega
  have ht := time_bounds hn hn'
  have he := slack_bound hm' hn'
  have hk : 0 ≤ phaseK := by linarith [phaseK_ge]
  have h₀ : 0 ≤ duration n := by linarith
  have h₁ : duration n*slack M n ≤ 1 := by
    have hM : (1:ℝ) ≤ M := by exact_mod_cast hm'
    apply (mul_le_mul ht.2 he (slack_nonneg _ _) (by positivity)).trans
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (le_self_pow₀ hM (by decide))
  have h₂ : √(duration n) ≤ duration n := by
    nlinarith only [sq_sqrt h₀,one_le_sqrt.mpr ht.1]
  constructor
  · have p : μ.expect (fun y => stepPrice (duration n) x y ^ 2) ≤ phaseK*slack M n := by
      simpa [dot] using hest.square
    apply (p.trans (mul_le_mul_of_nonneg_left he hk)).trans
    rw [mul_one_div]
    exact big_mesh hm
  · have h₃ (i : Fin 3) : μ.expect (fun y => (stepShape x y i)^2) ≤ 3*phaseK*duration n := by
      have t := hest.cross i i
      simp only [ite_true,norm_zero,mul_zero,add_zero,← sq] at t
      have h₄ : √(duration n) + duration n^2 * slack M n ≤ 2*duration n := by
        linarith only [h₂,mul_le_mul_of_nonneg_right h₁ h₀]
      linarith only [abs_le.mp t,mul_le_mul_of_nonneg_left h₄ hk,
        mul_le_mul_of_nonneg_right phaseK_ge h₀,h₀]
    apply (μ.mono (fun y => norm_square_bound (stepShape x y))).trans
    rw [Law.expect_sum,Fin.sum_univ_three]
    linarith only [h₃ 0,h₃ 1,h₃ 2]

/-- The payoff is allowed to be negative on discarded leaves. This keeps
the continuation a single quadratic function of the two displacements. -/
theorem finish_half {m : ℕ → ℕ} {cap : Triple} {A : Size} {P : ℝ}
    (hb : 4 ≤ B₀) (hd : 1 ≤ d)
    (hp : 0 ≤ P) (hm : 400 ≤ M) (hn : 2 ≤ n) (hn' : n ≤ M)
    (hl : duration n ≤ 2*B₀*d^2)
    (hest : Estimates phaseK (duration n) (slack M n) 0 x μ)
    (ok : ∀ y, ‖stepShape x y‖ ≤ reach B₀ d → |stepPrice (duration n) x y| ≤ 2 →
      Play J M m cap A y P) :
    ∃ f : Position → ℝ, (∀ y, Play J M m cap A y (f y)) ∧ P/2 ≤ μ.expect f := by
  let R := reach B₀ d
  have hr : 0 < R := by
    unfold R reach
    have : 0 < phaseK := by linarith [phaseK_ge]
    have : 0 < B₀ := by linarith
    have : 0 < d := by linarith
    positivity
  let f := fun y => P*(1-(stepPrice (duration n) x y)^2/4-‖stepShape x y‖^2/R^2)
  refine ⟨f,?_,?_⟩
  · intro y
    by_cases hy : 0 < f y
    · have hv := pos_of_mul_pos_right hy hp
      have hs : ‖stepShape x y‖ ≤ R := by
        have he : ‖stepShape x y‖^2/R^2 < 1 := by
          linarith only [hv,sq_nonneg (stepPrice (duration n) x y)]
        have := (div_lt_one (by positivity)).mp he
        nlinarith
      have hq : |stepPrice (duration n) x y| ≤ 2 := by
        nlinarith only [hv,show 0 ≤ ‖stepShape x y‖^2/R^2 by positivity,
          sq_abs (stepPrice (duration n) x y)]
      exact Play.weaken (mul_le_of_le_one_right hp (by
        linarith only [sq_nonneg (stepPrice (duration n) x y),show 0 ≤ ‖stepShape x y‖^2/R^2 by positivity]))
        (ok y hs hq)
    · exact Play.weaken (not_lt.mp hy) (Play.miss _ _)
  · obtain ⟨h₁,h₂⟩ := finish_error hm hn hn' hest
    have hk : 1 ≤ phaseK*B₀ := one_le_mul_of_one_le_of_one_le phaseK_ge (by linarith)
    have hr' : 9*phaseK*duration n ≤ R^2/4 := by
      have h₃ := mul_le_mul_of_nonneg_right hk (sq_nonneg d)
      have h₄ := mul_le_mul_of_nonneg_left hk (show 0 ≤ phaseK*B₀*d^2 by linarith [sq_nonneg d])
      unfold R reach
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ phaseK by linarith [phaseK_ge]),
        h₄,h₃,sq_nonneg d]
    have h₅ : μ.expect (fun y => ‖stepShape x y‖^2)/R^2 ≤ 1/4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold f
    rw [Law.expect_mul,Law.expect_sub,Law.expect_sub,Law.expect_const,
      Law.expect_div,Law.expect_div,← mul_one_div P]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₅]) hp

end BorderRank.Tripod.Capped
