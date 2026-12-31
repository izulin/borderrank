import BorderRank.Rectangle
import BorderRank.Circuit
/-! Sections 1 to 4. The lower bounds on actual tensor degenerations. -/
noncomputable section
namespace BorderRank
open Real Tripod
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms}

namespace Geometry
variable (G : Geometry K)

/-- Theorem 2.2, first part. -/
theorem conversion (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    {X Y : Tensor K} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (fx : 0 < (G.point h).f X) (fy : 0 < (G.point h).f Y) (c : Conv a X b Y) :
    conversionFactor exponent escapeFactor labelFactor *
      (1 + h.A^2*log a / ((G.point h).gap Y + h.A*√(log b))^2)^exponent ≤
      a * (G.point h).f X / (b*(G.point h).f Y) := by
  obtain ⟨esc,lab⟩ := compression (G.point h) G.rank (G.site h).placement (G.li h) hu hv
  exact (G.point h).system.conversion h.Apos h.A_le_t exp_pos_tripod escapeFactor_pos
    labelFactor_pos esc lab ha hb fx fy c

/-- Theorem 2.2, strict inequality with an absolute choice of λ. -/
theorem strict :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K] (G : Geometry K)
      {h : Arms}, h.t ≤ h.u → h.t ≤ h.v →
      ∀ {a b : ℕ} {X Y : Tensor K}, 0 < b → b ≤ a →
      0 < (G.point h).f X → 0 < (G.point h).f Y → Conv a X b Y → (G.point h).gap Y = 1 →
      (1+l*(log ((a:ℝ)/b)/(1/h.A^2+log b)))^exponent ≤
        a*(G.point h).f X/(b*(G.point h).f Y) := by
  obtain ⟨l,hl,t⟩ := strict_conversion.{max 1 u} exp_pos_tripod escapeFactor_pos labelFactor_pos
  refine ⟨l,hl,?_⟩
  intro K _ _ G h u v a b X Y hb hab x y c d
  obtain ⟨esc,lab⟩ := compression (G.point h) G.rank (G.site h).placement (G.li h) u v
  exact t (G.point h).system h.Apos h.A_le_t esc lab (X := X) (Y := Y) hb hab x y c d

/-- Equation (batch-lower), including N = 1. -/
theorem square_batches :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
      ∀ n r : ℕ, 0 < n → 0 < r →
      r * (n:ℝ)^(9/4:ℝ) * (1+l*(log n/(1+log r)))^exponent ≤
        br (batch r (square K n)) := by
  obtain ⟨l,hl,t⟩ := square_batch.{u} labelFactor_pos
  refine ⟨l,hl,?_⟩
  intro K _ _ G
  let s := G.point symmetric
  exact t s (shiftRuns s G.rank (G.site _).placement (le_refl _) (le_refl _)) (labels s (G.li _))

/-- The every-size lower bound in Theorem 1.1, with common cutoff,
and its consequences for ordinary rank and division-free circuits. -/
theorem square_lower :
    ∃ c : ℝ, (1:ℝ)/11550 < c ∧ ∃ N : ℕ,
      ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
      ∀ n : ℕ, N ≤ n →
      let L := (n:ℝ)^(9/4:ℝ) * log (n:ℝ)^c
      L ≤ br (square K n) ∧ L ≤ BorderRank.rank (square K n) ∧
        ∀ m : ℕ, Circuit.Computes (square K n) m → L ≤ 2*m := by
  obtain ⟨N,t⟩ := square_separation.{u} labelFactor_pos
  refine ⟨separationExponent,separationExponent_gt,N,?_⟩
  intro K _ _ G n hn
  let s := G.point symmetric
  have e := t s (shiftRuns s G.rank (G.site _).placement (le_refl _) (le_refl _))
    (labels s (G.li _)) n hn
  refine ⟨e,e.trans (by exact_mod_cast br_le_rank (square K n)),?_⟩
  intro m hm
  exact e.trans (by exact_mod_cast hm.border_bound)

end Geometry
end BorderRank
