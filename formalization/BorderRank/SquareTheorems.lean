import BorderRank.MainDensity
import BorderRank.TripodStrategy
import BorderRank.TripodTarget
import BorderRank.HeatStep

/-! # Theorems 1.1, 3.1 and 3.2
The local drift inequality, the finite game, its integer split schedule,
the common denominator construction and the sharing argument are all
discharged here. The only inputs over the coefficient field are the
arithmetic tensor geometry results specified by Geometry. -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Capped Filter Density Real Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem stopping : ∃ B, 1 ≤ B ∧ Targeting B := by
  obtain ⟨_,_,hb,hc,st⟩ := Heat.strategy Heat.reserve Heat.localStep
  exact targeting hb hc st

theorem capped_squares :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [Field K] [Infinite K] (G : Geometry K),
      (G.point symmetric).Capped C := by
  obtain ⟨_,hb,t⟩ := stopping
  exact ⟨_,stopCost_nonneg hb,fun G => G.moment hb t⟩

/-- Theorem 1.1. -/
theorem square_theorem :
    ∃ c C : ℝ, 1/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
      (∀ N : ℕ, N₀ ≤ N →
        (N:ℝ)^(9/4:ℝ) * log (N:ℝ)^c ≤ br (square K N) ∧
        (br (square K N):ℝ) ≤ C*(N:ℝ)^(9/4:ℝ)*√(log N)) ∧
      SquareDensity K := by
  obtain ⟨c,C,hc,hC,N₀,h⟩ := square_bounds.{u}
  obtain ⟨_,hb,t⟩ := stopping
  exact ⟨c,C,hc,hC,N₀,fun G => ⟨h G,G.density hb t⟩⟩

/-- Theorem 3.2, including existence of the minimizing sequence. -/
theorem batch_theorem :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
    ∃ b : ℕ → ℝ, BestBatch rate (overhead K) b ∧
    (∀ x : ℝ, x < √2 → ∀ᶠ m : ℕ in atTop, x ≤ mean b m) ∧
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m →
      (br (square K (2^m)):ℝ) ≤ exp (rate*m)*(m:ℝ)^((1:ℝ)/2-δ) →
      exp (-(δ^2+3*C/2+1))*(m:ℝ)^(δ^2) ≤ mean b m) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε) →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2-ε) ≤ br (square K N) ∧
       (br (square K N):ℝ) ≤ (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2+ε)) := by
  obtain ⟨C,hc,hl⟩ := capped_squares.{u}
  obtain ⟨_,hb,hu⟩ := powers_upper.{u}
  refine ⟨C,hc,?_⟩
  intro K _ _ G
  obtain ⟨b,h⟩ := bestBatch_exists rate_pos.le (overhead K)
  exact ⟨b,h,G.batch_mean hc hb hu (hl G) h⟩

/-- Theorem 3.1. There is no restriction on the maximizing batch size. -/
theorem trade_theorem :
    ∃ L : ℝ, 0 < L ∧ ∀ {K : Type u} [Field K] [Infinite K] (G : Geometry K),
    let s := G.point symmetric
    ∀ {X Y : Tensor K} {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      0 < s.f X → 0 < s.f Y → Conv a X b Y →
      ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal 1 a (overhead K) j r} (E j)) ∧
        ∀ J M : ℕ, 1 ≤ J →
          ∑ j ∈ Ico J (J+M), E j ≤
            L * s.ratio X Y a b ^ 2 * ray 1 (s.penalty Y b) M := by
  obtain ⟨C,hc,hl⟩ := capped_squares.{u}
  obtain ⟨B,hb,hu⟩ := powers_upper.{u}
  have := rate_pos
  exact ⟨Contact.uncapped B C,by unfold Contact.uncapped; positivity,
    fun G => (G.point symmetric).trade hc hb.le hu (hl G)⟩
end BorderRank
