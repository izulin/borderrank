import BorderRank.AvailableRemaining
import BorderRank.AvailableTensor
import BorderRank.AvailableWindow
import BorderRank.AvailableQuarter
import BorderRank.Established

/-! # Arithmetic Tensor Geometry at Finite Size

Statements of the main results. The integer-valued function
`borderRank` computes geometric border rank by extending the input field
to its algebraic closure. Generic tensor conversions are written over
the coefficient field of the degeneration.

Theorem 3.1 is `trade` in AvailableTensor, Theorem 4.2 is
`all_rectangles` in AvailableUnsorted, and the quadratic case of
Theorem 4.5 and second part of Theorem J.1 are `quadratic` and
`threshold_tail` in AvailableRemaining, all in this namespace. -/
noncomputable section
namespace BorderRank.Manuscript
open Real Tripod Tripod.Capped Tripod.Capped.Rect Filter Density Exceptional Finset MeasureTheory
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

/-- Every-size bounds and Appendix C. See `square_rank_separation` in V2 for Theorem 1.1. -/
theorem squares :
    ∃ c C : ℝ, 1/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ {K : Type u} [Field K],
      (∀ N : ℕ, N₀ ≤ N →
        let T := square K N
        let V := (N:ℝ)^(9/4:ℝ)
        V * log (N:ℝ)^c ≤ borderRank T ∧
        (borderRank T:ℝ) ≤ C*V*√(log N) ∧
        borderRank T ≤ rank T ∧
        ∀ m : ℕ, Circuit.Computes T m → rank T ≤ 2*m) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
          (((Icc 1 M).filter (fun j => ¬ Good (perCopy K) j (loss j))).card:ℝ)
           ≤ C * M / loss M) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, Good (perCopy K) j (loss j) →
          (∀ r : ℕ, 1 ≤ r → (j:ℝ)^((1:ℝ)/2 - ε) ≤ √(1 + log r) * perCopy K j r) ∧
          (j:ℝ)^((1:ℝ)/2 - ε) ≤ perCopy K j 1 ∧
            perCopy K j 1 ≤ (j:ℝ)^((1:ℝ)/2 + ε)) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ T : ℕ, 1 ≤ T →
        9 * T ≤ 10 * ((Icc 1 T).filter fun k =>
          9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good (perCopy K) j L).card).card) :=
  by
    simpa only [SquareDensity,perCopy_eq] using available.squares.{u}

/-- The uniform per-size lower bound for batches of squares. -/
theorem batch_bound :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K],
      ∀ n r : ℕ, 0 < n → 0 < r →
      r * (n:ℝ)^(9/4:ℝ) * (1+l*(log n/(1+log r)))^exponent ≤
        borderRank (batch r (square K n)) :=
  available.batch_bound.{u}

/-- Theorem 3.2. -/
theorem batches :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [Field K],
    ∃ b : ℕ → ℝ, BestBatch rate (perCopy K) b ∧
    (∀ x : ℝ, x < √2 → ∀ᶠ m : ℕ in atTop, x ≤ mean b m) ∧
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m →
      (borderRank (square K (2^m)):ℝ) ≤ exp (rate*m)*(m:ℝ)^((1:ℝ)/2-δ) →
      exp (-(δ^2+3*C/2+1))*(m:ℝ)^(δ^2) ≤ mean b m) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε) →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2-ε) ≤ borderRank (square K N) ∧
       (borderRank (square K N):ℝ) ≤ (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2+ε)) :=
  available.batches.{u}


/-- A common choice of contact point for both conversion theorems. -/
def placed (K : Type) [Field K] [Infinite K] (h : Arms) : Contact K h :=
  Classical.choose ((contacts K).escape h)

theorem placed_escape (K : Type) [Field K] [Infinite K] (h : Arms) :
    Escapes (placed K h) :=
  Classical.choose_spec ((contacts K).escape h)

/-- Theorem 2.1. Each auxiliary input can be chosen to be a square product. -/
theorem compression (K : Type) [Field K] [Infinite K] (h : Arms) :
    let s := placed K h
    1/11550 < exponent ∧ 0 < escapeFactor ∧ 0 < labelFactor ∧
    (∀ {r : ℕ} {X Y : Tensor K}, 0 < r → X.val ≠ 0 → Y.val ≠ 0 → batch r X ⊵ Y →
      escapeFactor * (1 + h.A*h.rho*log r/(s.gap Y)^2)^exponent ≤ r*s.f X / s.f Y) ∧
    (∀ r : ℕ, 0 < r → ∃ (m : ℕ) (Z : Tensor K), 0 < m ∧
      0 < s.f Z ∧ batch r (square K m) ⊵ Z ∧
      r*s.f (square K m) ≤ labelFactor*s.f Z ∧
      s.gap Z ≤ labelFactor * (1+h.A*√(log r))) :=
  ⟨exponent_gt,escapeFactor_pos,labelFactor_pos,Escapes.compress (placed_escape K h)⟩

/-- Theorem 2.2, including the strict bound for a center-tight output. -/
theorem conversion :
    1/11550 < exponent ∧ 0 < conversionFactor exponent escapeFactor labelFactor ∧
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type} [Field K] [Infinite K] (h : Arms),
      let s := placed K h
      ∀ {a b : ℕ} {X Y : Tensor K}, 0 < a → 0 < b →
      X.val ≠ 0 → Y.val ≠ 0 → Conv a X b Y →
      let η := a*s.f X/(b*s.f Y)
      let d := s.gap Y + h.A*√(log b)
      conversionFactor exponent escapeFactor labelFactor *
        (1 + h.A^2*log a / d^2)^exponent ≤ η ∧
      (b ≤ a → s.f Y = center h Y →
        (1+l*(log ((a:ℝ)/b)/(1/h.A^2+log b)))^exponent ≤ η) := by
  obtain ⟨l,hl,step⟩ := conversions.{0}
  refine ⟨exponent_gt,factor_pos escapeFactor_pos labelFactor_pos,l,hl,?_⟩
  intro K _ _ h
  exact step (placed K h) (placed_escape K h)

/-- Theorem 4.1 for all orderings of the three sides. -/
theorem all_batches :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K],
      ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → 0 < r →
        let P := exp (price (log a) (log b) (log c))
        r * P * (1+l * factor P (largest a b c) r)^((1:ℝ)/11550) ≤
          borderRank (batch r (mm K a b c)) :=
  available.all_shapes.{u}

/-- Theorem 4.3(i), uniform on boxes restricted to the strict region. -/
theorem moment (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K],
      ∀ {a b c : ℝ}, Boxed R a b c →
      let s := curve a b c - max (a+b) (max (b+c) (c+a))
      let H (N r : ℕ) := (borderRank (batch r (Fixed.product K a b c N)):ℝ) /
        (r*Fixed.priceAt a b c N)
      0 < s ∧ ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = 1/((1+s*log r)*H (2^j) r ^2)} (E j)) ∧
        ∀ M : ℕ, log (1+s*M)/s ≤ C*∑ j ∈ Icc 1 M, E j ∧
          (∑ j ∈ Icc 1 M, E j) ≤ C*(log (1+s*M)/s) :=
  available.moment.{u} R hr

/-- Theorem 4.3(i), both density conclusions, and the specialization of Theorem 4.1. -/
theorem fixed {a b c : ℝ} (p : Interior a b c) :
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
          W (2^j)*(j:ℝ)^((1:ℝ)/2-ε) ≤ B (2^j) ∧ B (2^j) ≤ W (2^j)*(j:ℝ)^((1:ℝ)/2+ε)) :=
  available.fixed.{u} p

/-- Theorem 4.3(ii). -/
theorem typical :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {K : Type u} [Field K],
        ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          let B := (borderRank (Fixed.product K a b c N):ℝ)
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤ B ∧
            B ≤ C * (N:ℝ)^(curve a b c) * √(log N) :=
  available.typical.{u}

/-- Theorem 4.3(iii). -/
theorem line :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {K : Type u} [Field K],
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          borderRank (mm K N N ⌈(N:ℝ)^β⌉₊) :=
  available.typical_line.{u}

/-- Theorem 4.4. -/
theorem widths {K : Type u} [Field K] {U : Set ℝ} {F : ℕ → ℝ}
    (hu : volume U ≠ 0) (pu : ∀ β ∈ U, 1/2 < β) (hf : ∀ N, 0 ≤ F N)
    (h : ∀ β ∈ U, ∃ A : ℝ, ∃ m : ℕ, ∀ N : ℕ, m ≤ N →
      (borderRank (mm K N N ⌈(N:ℝ)^β⌉₊):ℝ) ≤ widthPrice N β * (A*F N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ N : ℕ, m ≤ N → c*√(log N) ≤ F N :=
  available.widths.{u} hu pu hf h

/-- The uniform lower bound throughout and above the window. -/
theorem gap_window :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {K : Type u} [Field K], ∀ β : ℝ, 0 < β → β ≤ 1 → -ε ≤ t N β →
        (1+δ)*(N:ℝ)^price 1 1 β ≤ borderRank (mm K N ⌈(N:ℝ)^β⌉₊ N) :=
  available.gap_window.{u}

/-- Unbounded overhead as t tends to infinity for subpolynomial batches. -/
theorem large_window (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {K : Type u} [Field K] (N r : ℕ) (β : ℝ),
      1 < N → 1 ≤ r → 0 < β → β ≤ 1 → D ≤ t N β → D*(1+log r) ≤ log N →
        B * (r * (N:ℝ)^price 1 1 β) ≤
          borderRank (batch r (mm K N ⌈(N:ℝ)^β⌉₊ N)) :=
  available.large_window.{u} B

open Tracking

/-- Theorem 4.5 above the quadratic regime. -/
theorem curves {K : Type u} [Field K] {α : ℝ}
    (ha : 1/2 < α) (hb : α < 1) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (borderRank (mm K N (width α N) N):ℝ) ≤ D * Tracking.price α N * (log N)^(α-1/2)) ∧
    ∀ (C : ℝ) (E : Set ℕ), 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ E →
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ (C * (j:ℝ)^(2-2*α)) ∧
          (borderRank (batch r (mm K (2^j) (width α (2^j)) (2^j))):ℝ) ≤
            ε * (r * Tracking.price α (2^j) * (log ((2:ℝ)^j))^(α-1/2))) →
      Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) :=
  available.curves_all.{u} ha hb

/-- Quantitative form of the density-zero conclusion in Theorem 4.5. -/
theorem counts {K : Type u} [Field K] {α C : ℝ}
    (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ M : ℕ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico M (2*M)).filter (fun j => ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ cap α C j ∧
        (borderRank (batch r (mm K (2^j) (width α (2^j)) (2^j))):ℝ) ≤
          u * (r * Tracking.price α (2^j) * (log ((2:ℝ)^j))^(α-1/2)))).card ≤ D*u*M :=
  available.counts.{u} ha hb hc

/-- The quantitative example at α = 3/4. -/
theorem quarter (K : Type u) [Field K] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico ⌈logb 2 X⌉₊ ⌈logb 2 (X^2)⌉₊).filter (fun j : ℕ =>
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ √(j:ℝ) ∧
          (borderRank (batch r (mm K (2^j) (width (3/4) (2^j)) (2^j))):ℝ) ≤
            u * (r * Tracking.price (3/4) (2^j) * (log ((2:ℝ)^j))^((1:ℝ)/4)))).card ≤
        D*u*log X :=
  available.quarter.{u} K

/-- Theorem J.1 near and above the threshold. -/
theorem threshold_lower :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ M : ℝ, 1 ≤ M → ∃ W : ℝ,
      ∀ {K : Type u} [Field K],
        ∀ U V N : ℕ, 0 < N → N ≤ V → 1 < V → V ≤ U →
        let x := log U
        let y := log V
        let w := x+y
        x ≤ M*y → W ≤ w → x*y/w-ε*y/√w ≤ log N →
        (1+δ)*exp (logPrice U V N) ≤ (borderRank (mm K U V N):ℝ) :=
  available.threshold_rect.{u}

/-- The gap at the width ⌈√N⌉. -/
theorem threshold :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K],
        (1+δ)*(N:ℝ)^2 ≤ borderRank (mm K N ⌈√(N:ℝ)⌉₊ N) ∧
        (borderRank (mm K N ⌈√(N:ℝ)⌉₊ N):ℝ) ≤ (2+ε)*(N:ℝ)^2 :=
  available.threshold_middle.{u}

end BorderRank.Manuscript
