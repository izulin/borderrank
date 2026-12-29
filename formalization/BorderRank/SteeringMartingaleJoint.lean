import BorderRank.SteeringMartingalePath
import BorderRank.SteeringMartingaleBounds

/-! # The simultaneous favorable event on an adaptive schedule -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Real Finset Phase

variable {S : Schedule} {z : Triple} {N : ℕ} {r ε loss : ℕ → ℝ}
  {L C a δ B : ℝ}

def check (z : Triple) (r : ℕ → ℝ) (B a δ : ℝ) (j : ℕ) (x : Position) : Prop :=
  Phase.test (prices z) (r 0^5) B (r j^5) (weight a δ (r j)) (Move.start z x)

def V (z : Triple) (r : ℕ → ℝ) (B a δ : ℝ) (j : ℕ) (x : Position) : ℝ :=
  charge (prices z) (r 0^5) B (r j^5) (weight a δ (r j)) (Move.start z x)

/-- Local approximation of the charge by an ideal phase. This can be
applied per entry, with different conditional laws for different entries. -/
def PhaseStep (S : Schedule) (z : Triple) (r ε loss : ℕ → ℝ)
    (B a δ C : ℝ) (j : ℕ) (x : Position) : Prop :=
  ∃ (μ : Law Phase) (b : Bounds),
    Control C (r (j+1)) (ε j) b ∧
    Moments (prices z) (r j^5) (r (j+1)^5) (Move.start z x) μ b ∧
    (evolve S.K (S.first j) (S.plan j x) x).expect (V z r B a δ (j+1)) ≤
      μ.expect (charge (prices z) (r 0^5) B (r (j+1)^5) (weight a δ (r (j+1)))) + loss j

/-- At least a quarter of the original weight meets all price, shape
and wire tests. The explicit allowances are 1/8 each for four phase
costs, 1/8 for gain rounding, and 1/8 for the wire tests. -/
theorem quarter
    (hr : ∀ j ≤ N, 0 < r j) (hs : ∀ j < N, Step L (r j) (r (j+1)))
    (hC : 0 ≤ C) (hL : 0 < L) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hκ : 0 ≤ S.κ) (he : ∀ j < N, 0 ≤ ε j) (hℓ : ∀ j < N, 0 ≤ loss j)
    (ht : S.accept = check z r B a δ)
    (hl : ∀ j < N, ∀ x, S.accept j x → S.first j + (S.plan j x).length = S.first (j+1))
    (hw : ∀ j < N, ∀ x, S.accept j x → Wire S.K S.κ S.d (S.first j) (S.plan j x))
    (hm : ∀ j < N, ∀ x, S.accept j x → PhaseStep S z r ε loss B a δ C j x)
    (hscale : 8*(19*C+2*L^2)*(160*L) ≤ r N)
    (hweight : 48*C*δ*L ≤ 1) (hprice : 16 * (∑ j ∈ range N, ε j) ≤ B)
    (hloss : (∑ j ∈ range N, loss j) ≤ 1/8)
    (x : Position) (hx : V z r B a δ 0 x ≤ 1/8)
    (hwire : wireCharge S.κ S.d (S.first 0) x ≤ 1/8) :
    1/4 ≤ value S N 0 x := by
  have hB' := zero_lt_one.trans_le hB
  let b := fun j => budget C L a δ (r j)
  let c := fun j => b (j+1) - b j + 2/B*ε j + loss j
  have hc (j : ℕ) (hj : j < N) : 0 ≤ c j := by
    have h₁ := (hs j hj).charge hL
    have h₂ := (hs j hj).extra_charge hL ha
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 19*C+2*L^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*C*δ by positivity)
    have hr₀ := hr _ hj
    have hn : 0 ≤ extra a (r (j+1)^5) := (extra_bounds ha (by positivity)).1
    have h₅ : 0 ≤ 3*C*δ*(extra a (r (j+1)^5)/r (j+1)^6) := by positivity
    have h₆ : 0 ≤ (19*C+2*L^2)*(1/r (j+1)^2) := by positivity
    unfold c b budget
    linarith only [h₃,h₄,h₅,h₆,hℓ j hj,mul_nonneg (by positivity : 0 ≤ 2/B) (he j hj)]
  have hv (j : ℕ) (hj : j ≤ N) (y : Position) : 0 ≤ V z r B a δ j y :=
    charge_nonneg (weight_pos ha hd (hr _ hj)).le _ _ _ _ _
  have hbad (j : ℕ) (hj : j ≤ N) (y : Position) (hy : ¬S.accept j y) :
      1 ≤ V z r B a δ j y := by
    rw [ht] at hy
    exact failed_test (weight_pos ha hd (hr _ hj)).le hB' hy
  have hstep (j : ℕ) (hj : j < N) (y : Position) (hy : S.accept j y) :
      (evolve S.K (S.first j) (S.plan j y) y).expect (V z r B a δ (j+1)) ≤
        V z r B a δ j y + c j := by
    obtain ⟨μ,b',hctrl,hmo,hmove⟩ := hm j hj y hy
    rw [ht] at hy
    unfold check at hy
    have hd'₁ := drift hB' (pow_pos (hr _ hj) 5) (pow_le_pow_left₀ (hr _ hj).le
      (hs j hj).mono 5) (weight_pos ha hd (hr _ hj))
      (weight_mono ha hd (hr _ hj).le (hs j hj).mono) hy hmo
    have hd'₂ := charge_le (hs j hj) hctrl hC hL hB ha hd hd'
    unfold c b V at *
    linarith only [hmove,hd'₁,hd'₂]
  have hlow := lower hκ hc hv hbad hl hw hstep (show 0+N = N by omega) x
  rw [Nat.Ico_zero_eq_range] at hlow
  have h₁ : (19*C+2*L^2)*(160*L)*(1/r N) ≤ 1/8 := by
    have hp := hr N le_rfl
    field_simp
    linarith
  have h₂ : 2/B * (∑ j ∈ range N, ε j) ≤ 1/8 := by
    field_simp
    linarith
  have h₃ : b N ≤ 1/4 := by
    have h := mul_le_of_le_one_right (show 0 ≤ 6*C*δ*L by positivity)
      (show reserve a (r N^5) ≤ 1 from min_le_left _ _)
    unfold b budget
    linarith
  have h₄ : 0 ≤ b 0 := by
    have hn : 0 ≤ reserve a (r 0^5) :=
      le_min zero_le_one (div_nonneg ha (pow_nonneg (hr 0 (Nat.zero_le _)).le 5))
    have h := hr 0 (Nat.zero_le _)
    unfold b budget
    positivity
  unfold c at hlow
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub b,← mul_sum] at hlow
  linarith only [hlow,h₂,h₃,h₄,hloss,hx,hwire]

end BorderRank.Steering.GoodPath
