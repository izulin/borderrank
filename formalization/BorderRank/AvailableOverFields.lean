import BorderRank.AvailableClosure
import BorderRank.AvailableCurves
import BorderRank.AvailableThreshold
import BorderRank.AvailableSquare
import BorderRank.AvailableFixed

/-! # Statements over the input field

The integer-valued function `borderRank` takes the algebraic closure
internally. All quantifiers here are over the input field, without any
infinitude or characteristic requirement. -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Capped Filter Density Real Finset MeasureTheory Exceptional
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

def perCopy (K : Type u) [Field K] (j r : ℕ) :=
  (borderRank (batch r (square K (2^j))):ℝ) / ((r:ℝ) * exp (rate*j))

theorem perCopy_eq (K : Type u) [Field K] :
    perCopy K = overhead (AlgebraicClosure K) := by
  funext j r
  rw [perCopy,borderRank_batch]
  rfl

namespace Available

theorem squares (av : Available) :
    ∃ c C : ℝ, 1/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ {K : Type u} [Field K],
      (∀ N : ℕ, N₀ ≤ N →
        let T := square K N
        let V := (N:ℝ)^(9/4:ℝ)
        V * log (N:ℝ)^c ≤ borderRank T ∧
        (borderRank T:ℝ) ≤ C*V*√(log N) ∧
        borderRank T ≤ rank T ∧
        ∀ m : ℕ, Circuit.Computes T m → rank T ≤ 2*m) ∧
      SquareDensity (AlgebraicClosure K) := by
  obtain ⟨c,C,hc,hC,N₀,h⟩ := av.square_theorem.{u}
  refine ⟨c,C,hc,hC,N₀,?_⟩
  intro K _
  obtain ⟨lo,den⟩ := h (K:=AlgebraicClosure K)
  refine ⟨?_,den⟩
  intro N hn T V
  refine ⟨?_,?_,borderRank_le_rank T,fun _ hm => hm.rank_bound⟩
  · rw [show T = mm K N N N from rfl,borderRank_mm]
    exact (lo N hn).1
  rw [show T = mm K N N N from rfl,borderRank_mm]
  exact (lo N hn).2

theorem batches (av : Available) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [Field K],
    ∃ b : ℕ → ℝ, BestBatch rate (perCopy K) b ∧
    (∀ x : ℝ, x < √2 → ∀ᶠ m : ℕ in atTop, x ≤ mean b m) ∧
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m →
      (borderRank (square K (2^m)):ℝ) ≤ exp (rate*m)*(m:ℝ)^((1:ℝ)/2-δ) →
      exp (-(δ^2+3*C/2+1))*(m:ℝ)^(δ^2) ≤ mean b m) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε) →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2-ε) ≤ borderRank (square K N) ∧
       (borderRank (square K N):ℝ) ≤ (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2+ε)) := by
  obtain ⟨C,hc,h⟩ := av.batch_theorem.{u}
  refine ⟨C,hc,?_⟩
  intro K _
  simpa only [perCopy_eq,square,borderRank_mm] using h (K:=AlgebraicClosure K)

theorem all_batches (av : Available) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K],
    ∀ a b c r : ℕ, 0 < c → c ≤ a → c ≤ b → 0 < r →
      let P := exp (logPrice a b c)
      r * P * (1+l * factor P (a*b:ℝ) r)^((1:ℝ)/11550) ≤
        borderRank (batch r (mm K a b c)) := by
  obtain ⟨l,hl,h⟩ := av.every_shape.{u}
  refine ⟨l,hl,?_⟩
  intro K _
  simpa only [borderRank_batch] using h (K:=AlgebraicClosure K)

theorem fixed (av : Available) {a b c : ℝ} (p : Interior a b c) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {K : Type u} [Field K],
      let B (N : ℕ) := (borderRank (Fixed.product K a b c N):ℝ)
      let W (N : ℕ) := (N:ℝ)^curve a b c
      (∀ N : ℕ, N₀ ≤ N → W N * (log N)^((1:ℝ)/11550) ≤ B N) ∧
      (∀ᶠ N : ℕ in atTop, B N ≤ C * W N * √(log N)) ∧
      ∃ (L : ℝ) (P Q : ℕ → Prop), 0 < L ∧
        (∀ M : ℕ, 1 ≤ M → (1/2)*log ((M:ℝ)+1) ≤ ∑ j ∈ (Icc 1 M).filter P, 1/(j:ℝ)) ∧
        (∀ j : ℕ, 1 ≤ j → P j →
          W (2^j)*√(j:ℝ) ≤ L*B (2^j) ∧ B (2^j) ≤ L*W (2^j)*√(j:ℝ)) ∧
        Tendsto (fun M : ℕ => (((Icc 1 M).filter (fun j => ¬ Q j)).card:ℝ)/M) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, Q j →
          W (2^j)*(j:ℝ)^((1:ℝ)/2-ε) ≤ B (2^j) ∧ B (2^j) ≤ W (2^j)*(j:ℝ)^((1:ℝ)/2+ε)) := by
  obtain ⟨N,C,pC,h⟩ := av.fixed_shape_theorem.{u,u} p
  exact ⟨N,C,pC,fun {K} _ => h (algebraMap K (AlgebraicClosure K))⟩

theorem typical (av : Available) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {K : Type u} [Field K],
        ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          let B := (borderRank (Fixed.product K a b c N):ℝ)
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤ B ∧
            B ≤ C * (N:ℝ)^(curve a b c) * √(log N) := by
  filter_upwards [av.typical_shapes.{u,u}] with p hp
  intro a b c h K _
  exact hp h (algebraMap K (AlgebraicClosure K))

theorem line (av : Available) (count : LineCount.{0}) :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {K : Type u} [Field K],
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          borderRank (mm K N N ⌈(N:ℝ)^β⌉₊) := by
  filter_upwards [av.typical_width.{u} count] with β hβ
  intro hb K _
  simpa only [borderRank_mm] using hβ hb (K:=AlgebraicClosure K)

theorem widths (av : Available) {K : Type u} [Field K] {U : Set ℝ} {F : ℕ → ℝ}
    (hu : volume U ≠ 0) (pu : ∀ β ∈ U, 1/2 < β) (hf : ∀ N, 0 ≤ F N)
    (h : ∀ β ∈ U, ∃ A : ℝ, ∃ m : ℕ, ∀ N : ℕ, m ≤ N →
      (borderRank (mm K N N ⌈(N:ℝ)^β⌉₊):ℝ) ≤ widthPrice N β * (A*F N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ N : ℕ, m ≤ N → c*√(log N) ≤ F N := by
  apply av.common_width (K:=AlgebraicClosure K) hu pu hf
  simpa only [borderRank_mm,widthRank] using h

end Available

theorem rectangles (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K],
      ∀ a b c : ℕ, 0 < c → c ≤ a → c ≤ b → log a ≤ A*log b → log b ≤ A*log a →
        let P := exp (logPrice a b c)
        (borderRank (mm K a b c):ℝ) ≤ C * P * (1+√(log (P/((a:ℝ)*b)))) := by
  obtain ⟨C,p,h⟩ := all_shapes_upper.{u} A ha
  refine ⟨C,p,?_⟩
  intro K _
  simpa only [borderRank_mm] using h (F:=AlgebraicClosure K)

end BorderRank
