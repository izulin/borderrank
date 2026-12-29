import BorderRank.Available
import BorderRank.TrackingCurves
import BorderRank.ThresholdTail

/-! # Rectangles, the threshold and moving-width estimates -/
noncomputable section
namespace BorderRank.Available
open Real Tripod Filter Finset Characteristic
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1450000
universe u

theorem every_shape (av : Available) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K],
    ∀ a b c r : ℕ, 0 < c → c ≤ a → c ≤ b → 0 < r →
      let P := exp (logPrice a b c)
      r * P * (1+l * factor P (a*b:ℝ) r)^((1:ℝ)/11550) ≤ br (batch r (mm K a b c)) := by
  obtain ⟨l,hl,h⟩ := BorderRank.every_shape.{0}
  refine ⟨l,hl,?_⟩
  intro K _ _
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [batches_eq eq] using h G

theorem threshold_lower (av : Available) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ M : ℝ, 1 ≤ M → ∃ W : ℝ,
      ∀ {K : Type u} [Field K] [Infinite K],
        ∀ U V N : ℕ, 0 < N → N ≤ V → 1 < V → V ≤ U →
        let x := log U
        let y := log V
        let w := x+y
        x ≤ M*y → W ≤ w → x*y/w-ε*y/√w ≤ log N →
        (1+δ)*exp (logPrice U V N) ≤ (br (mm K U V N):ℝ) := by
  obtain ⟨ε,δ,he,hd,h⟩ := Moving.threshold_lower.{0}
  refine ⟨ε,δ,he,hd,?_⟩
  intro M hM
  obtain ⟨W,hW⟩ := h M hM
  refine ⟨W,?_⟩
  intro K _ _
  obtain ⟨L,_,_,eq,G,ctl⟩ := av.atField K
  simpa only [price_eq eq] using hW G ctl

open Tracking
variable {K : Type u} [Field K] [Infinite K] {α C : ℝ}

/-- Quantitative bound for all choices of the batch size simultaneously. -/
theorem curve_count (av : Available) (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ M : ℕ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico M (2*M)).filter (cheap K α C u)).card ≤ D*u*M := by
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  have e : Average K α := by
    simpa only [Average,ratio,Tracking.cost,batches_eq eq] using average G ha hb
  exact count ha hb hc e

theorem curves (av : Available) (ha : 1/2 < α) (hb : α < 1) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (br (mm K N (width α N) N):ℝ) ≤ D * price α N * (log N)^(α-1/2)) ∧
    ∀ (C : ℝ) (E : Set ℕ), 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ E →
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ (C * (j:ℝ)^(2-2*α)) ∧
          (br (batch r (mm K (2^j) (width α (2^j)) (2^j))):ℝ) ≤
            ε * (r * price α (2^j) * (log ((2:ℝ)^j))^(α-1/2))) →
      Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [price_eq eq,batches_eq eq] using Tracking.curves G ha hb

end BorderRank.Available
