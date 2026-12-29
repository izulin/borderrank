import BorderRank.TrackingPackets

/-! The inverse grid length and the transition profile. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Finset Tripod Tripod.Sharing
universe u
variable {F : Type u} [Field F] {α : ℝ} {M J B : ℕ}

def profile (α : ℝ) (M B : ℕ) :=
  1 / (1 + scale α M) + √(log B / M)

theorem profile_nonneg (α : ℝ) (M B : ℕ) : 0 ≤ profile α M B := by
  unfold profile scale
  positivity

namespace Block
variable (p : Block α M)
include p

theorem scale_identity : scale α M * spread α M = √M := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast p.large
  rw [scale,spread,← rpow_add hp,show α-1/2+(1-α)=1/2 by ring,sqrt_eq_rpow]

end Block
end BorderRank.Tracking
