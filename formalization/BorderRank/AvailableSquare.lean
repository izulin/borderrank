import BorderRank.Available
import BorderRank.SquareTheorems

/-! # Squares and conversions in every characteristic -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Capped Filter Density Real Finset Characteristic
open scoped Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Theorem 3.2 for every contact spectrum. The trade inequality only
needs Li's semidirect sum law, which holds for any such spectrum. -/
theorem trade_contacts :
    ∃ L : ℝ, 0 < L ∧ ∀ {K : Type u} [Field K] [Infinite K]
    (s : Contact K symmetric) {X Y : Tensor K} {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      0 < s.f X → 0 < s.f Y → Conv a X b Y →
      ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal 1 a (overhead K) j r} (E j)) ∧
        ∀ J M : ℕ, 1 ≤ J →
          ∑ j ∈ Ico J (J+M), E j ≤
            L * s.ratio X Y a b ^ 2 * ray 1 (s.penalty Y b) M := by
  obtain ⟨D,hd,t⟩ := stopping
  obtain ⟨B,hb,hu⟩ := powers_upper.{u}
  have hc := stopCost_nonneg hd
  have := rate_pos
  refine ⟨Contact.uncapped B (stopCost D),by unfold Contact.uncapped; positivity,?_⟩
  intro K _ _ s
  exact s.trade hc hb.le hu (capped_of s s.semidirect
    (mul_nonneg (by linarith) (sq_nonneg _)) (net hd t))

namespace Available

theorem square_theorem (av : Available) :
    ∃ c C : ℝ, 1/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ {K : Type u} [Field K] [Infinite K],
      (∀ N : ℕ, N₀ ≤ N →
        (N:ℝ)^(9/4:ℝ) * log (N:ℝ)^c ≤ br (square K N) ∧
        (br (square K N):ℝ) ≤ C*(N:ℝ)^(9/4:ℝ)*√(log N)) ∧
      SquareDensity K := by
  obtain ⟨c,C,hc,hC,N₀,h⟩ := BorderRank.square_theorem.{0}
  refine ⟨c,C,hc,hC,N₀,?_⟩
  intro K _ _
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [square,price_eq eq,SquareDensity,overhead_eq eq] using h G

theorem square_batches (av : Available) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K],
      ∀ n r : ℕ, 0 < n → 0 < r →
      r * (n:ℝ)^(9/4:ℝ) * (1+l*(log n/(1+log r)))^exponent ≤
        br (batch r (square K n)) := by
  obtain ⟨l,hl,h⟩ := Geometry.square_batches.{0}
  refine ⟨l,hl,?_⟩
  intro K _ _
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [square,batches_eq eq] using h G

/-- The statements about exact rank and formal polynomial circuits
allow arbitrary base fields, including finite ones. -/
theorem over_base (av : Available) :
    ∃ c : ℝ, (1:ℝ)/11550 < c ∧ ∃ N : ℕ,
      ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Infinite L],
      ∀ e : K →+* L, ∀ n : ℕ, N ≤ n →
      let t := (n:ℝ)^(9/4:ℝ) * Real.log (n:ℝ)^c
      t ≤ geometricRank e (square K n) ∧ t ≤ rank (square K n) ∧
        ∀ m : ℕ, Circuit.Computes (square K n) m → t ≤ 2*m := by
  obtain ⟨c,_,hc,_,N,h⟩ := av.square_theorem.{v}
  refine ⟨c,hc,N,?_⟩
  intro K L _ _ _ e n hn t
  have p : t ≤ geometricRank e (square K n) := by
    rw [geometricRank,mm_over]
    exact (h (K:=L) |>.1 n hn).1
  have q := p.trans (Nat.cast_le.mpr (geometric_le_rank _ _))
  refine ⟨p,q,fun m hm => q.trans ?_⟩
  exact_mod_cast hm.rank_bound

theorem batch_theorem (av : Available) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [Field K] [Infinite K],
    ∃ b : ℕ → ℝ, BestBatch rate (overhead K) b ∧
    (∀ x : ℝ, x < √2 → ∀ᶠ m : ℕ in atTop, x ≤ mean b m) ∧
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m →
      (br (square K (2^m)):ℝ) ≤ exp (rate*m)*(m:ℝ)^((1:ℝ)/2-δ) →
      exp (-(δ^2+3*C/2+1))*(m:ℝ)^(δ^2) ≤ mean b m) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε) →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2-ε) ≤ br (square K N) ∧
       (br (square K N):ℝ) ≤ (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2+ε)) := by
  obtain ⟨C,hc,h⟩ := BorderRank.batch_theorem.{0}
  refine ⟨C,hc,?_⟩
  intro K _ _
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [square,price_eq eq,overhead_eq eq] using h G

end Available
end BorderRank
