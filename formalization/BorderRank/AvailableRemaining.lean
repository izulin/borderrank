import BorderRank.AvailableOverFields
import BorderRank.ExceptionalLine

/-! # The moment and threshold estimates over the input field -/
noncomputable section
namespace BorderRank
open Real Tripod Tripod.Capped.Rect Filter Exceptional Finset MeasureTheory
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

namespace Available

theorem batch_bound (av : Available) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K],
      ∀ n r : ℕ, 0 < n → 0 < r →
      r * (n:ℝ)^(9/4:ℝ) * (1+l*(log n/(1+log r)))^exponent ≤
        borderRank (batch r (square K n)) := by
  obtain ⟨l,hl,h⟩ := av.square_batches.{u}
  refine ⟨l,hl,?_⟩
  intro K _
  simpa only [square,borderRank_batch] using h (K:=AlgebraicClosure K)

theorem moment (av : Available) (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K],
      ∀ {a b c : ℝ}, Boxed R a b c →
      let s := curve a b c - max (a+b) (max (b+c) (c+a))
      let H (N r : ℕ) := (borderRank (batch r (Fixed.product K a b c N)):ℝ) /
        (r*Fixed.priceAt a b c N)
      0 < s ∧ ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = 1/((1+s*log r)*H (2^j) r ^2)} (E j)) ∧
        ∀ M : ℕ, log (1+s*M)/s ≤ C*∑ j ∈ Icc 1 M, E j ∧
          (∑ j ∈ Icc 1 M, E j) ≤ C*(log (1+s*M)/s) := by
  obtain ⟨C,hc,h⟩ := av.fixed_shape_moment.{u,u} R hr
  exact ⟨C,hc,fun {K} _ {_ _ _} p => h (algebraMap K (AlgebraicClosure K)) p⟩

theorem typical_line (av : Available) :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {K : Type u} [Field K],
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          borderRank (mm K N N ⌈(N:ℝ)^β⌉₊) :=
  av.line.{u} Exceptional.Line.count

theorem threshold_rect (av : Available) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ M : ℝ, 1 ≤ M → ∃ W : ℝ,
      ∀ {K : Type u} [Field K],
        ∀ U V N : ℕ, 0 < N → N ≤ V → 1 < V → V ≤ U →
        let x := log U
        let y := log V
        let w := x+y
        x ≤ M*y → W ≤ w → x*y/w-ε*y/√w ≤ log N →
        (1+δ)*exp (logPrice U V N) ≤ (borderRank (mm K U V N):ℝ) := by
  obtain ⟨ε,δ,he,hd,h⟩ := av.threshold_lower.{u}
  refine ⟨ε,δ,he,hd,?_⟩
  intro M hM
  obtain ⟨W,hW⟩ := h M hM
  refine ⟨W,?_⟩
  intro K _
  simpa only [borderRank_mm] using hW (K:=AlgebraicClosure K)

theorem threshold_middle (av : Available) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K],
        (1+δ)*(N:ℝ)^2 ≤ borderRank (mm K N ⌈√(N:ℝ)⌉₊ N) ∧
        (borderRank (mm K N ⌈√(N:ℝ)⌉₊ N):ℝ) ≤ (2+ε)*(N:ℝ)^2 := by
  obtain ⟨δ,hd,h⟩ := av.threshold.{u}
  refine ⟨δ,hd,?_⟩
  intro ε hε
  filter_upwards [h ε hε] with N hn
  intro K _
  simpa only [borderRank_mm] using hn (K:=AlgebraicClosure K)

open Tracking
theorem counts (av : Available) {K : Type u} [Field K] {α C : ℝ}
    (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ M : ℕ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico M (2*M)).filter (fun j => ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ cap α C j ∧
        (borderRank (batch r (mm K (2^j) (width α (2^j)) (2^j))):ℝ) ≤
          u * (r * Tracking.price α (2^j) * (log ((2:ℝ)^j))^(α-1/2)))).card ≤ D*u*M := by
  obtain ⟨D,p,h⟩ := av.curve_count (K:=AlgebraicClosure K) ha hb hc
  refine ⟨D,p,?_⟩
  filter_upwards [h] with M hm
  intro u hu
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hm u hu)
  intro j hi
  obtain ⟨hi,r,hr,hc',hρ⟩ := mem_filter.mp hi
  rw [borderRank_batch] at hρ
  exact mem_filter.mpr ⟨hi,r,hr,hc',hρ⟩

theorem curves_all (av : Available) {K : Type u} [Field K] {α : ℝ}
    (ha : 1/2 < α) (hb : α < 1) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (borderRank (mm K N (width α N) N):ℝ) ≤ D * Tracking.price α N * (log N)^(α-1/2)) ∧
    ∀ (C : ℝ) (E : Set ℕ), 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ E →
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ (C * (j:ℝ)^(2-2*α)) ∧
          (borderRank (batch r (mm K (2^j) (width α (2^j)) (2^j))):ℝ) ≤
            ε * (r * Tracking.price α (2^j) * (log ((2:ℝ)^j))^(α-1/2))) →
      Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) := by
  simpa only [borderRank_mm,borderRank_batch] using av.curves (K:=AlgebraicClosure K) ha hb

end Available

namespace Manuscript

/-- Theorem 4.5, the quadratic regime. -/
theorem quadratic {α : ℝ} (ha : α ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K],
      (N:ℝ)^2 ≤ borderRank (mm K N (Tracking.width α N) N) ∧
      (borderRank (mm K N (Tracking.width α N) N):ℝ) ≤ C * (N:ℝ)^2 := by
  obtain ⟨C,p,h⟩ := Tracking.quadratic.{u} ha
  refine ⟨C,p,?_⟩
  filter_upwards [h] with N hn
  intro K _
  simpa only [borderRank_mm] using hn (F:=AlgebraicClosure K)

/-- Theorem J.1, the tail below the threshold. -/
theorem threshold_tail (M : ℝ) (hm : 1 ≤ M) :
    ∃ c W : ℝ, 0 < c ∧ ∀ {K : Type u} [Field K] (U V N : ℕ),
      0 < N → N ≤ V → 1 < V → V ≤ U →
      let x := log U
      let y := log V
      let w := x+y
      x ≤ M*y → W ≤ w → ∀ u : ℝ, 1 ≤ u → log N ≤ x*y/w-u*y/√w →
        (U:ℝ)*V ≤ borderRank (mm K U V N) ∧
        (borderRank (mm K U V N):ℝ) ≤ (U:ℝ)*V*(1+128*(exp (-(c*u^2))+1/w)) := by
  obtain ⟨c,W,hc,h⟩ := BorderRank.threshold_tail.{u} M hm
  refine ⟨c,W,hc,?_⟩
  intro K _
  simpa only [borderRank_mm] using h (K:=AlgebraicClosure K)

end Manuscript
end BorderRank
