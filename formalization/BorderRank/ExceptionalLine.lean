import BorderRank.LineCover
import BorderRank.ExceptionalLineTrial
import BorderRank.FixedTheorems

/-! Theorem 4.3(iii). The single exceptional set on the line works in all
characteristics. The shape has two equal sides of length N. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank
open Filter Real MeasureTheory Tripod Exceptional
universe u v

namespace Exceptional.Line
theorem success : Success := fun f => trial drift f

theorem count : LineCount.{u} := Stop.line_count (cover success)
end Exceptional.Line

theorem typical_widths :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
        Geometry K → ∀ e : F →+* K, ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          geometricRank e (mm F N N ⌈(N:ℝ)^β⌉₊) := by
  filter_upwards [one_parameter Line.count.{u}] with β h
  intro p F K _ _ _ G e
  simp only [geometricRank,mm_over]
  exact h p G

end BorderRank
