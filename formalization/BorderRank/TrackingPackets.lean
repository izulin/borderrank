import BorderRank.TrackingGrid
import BorderRank.TripodCollect

/-! Applying packet sharing after a stopping rule. It suffices to
control total yield over the grid. A lower bound at each width
separately would be stronger than necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Tripod Tripod.Sharing Finset
universe u
variable {F : Type u} [Field F] {α : ℝ} {M J B : ℕ}

def input (F : Type u) [Field F] (α : ℝ) (j : ℕ) :=
  mm F (2^j) (2^j) (width α (2^j))

theorem input_cost (F : Type u) [Field F] (α : ℝ) (j b : ℕ) :
    (br (batch b (input F α j)):ℝ) = cost F α (2^j) b := by
  rw [input,cost,rotate_eq F b (2^j) (2^j) (width α (2^j)) |>.symm]

def Adds {h : Arms} (s : Contact F h) (α : ℝ) (J : ℕ)
    {n : ℕ} (b : Fin n → ℕ) (C T : Tensor F) (y : ℝ) :=
  y ≤ 1 ∧ ∃ (a : ℕ) (W : Fin n → Tensor F) (m : Fin n → ℕ),
    0 < a ∧ (a:ℝ) ≤ 2*s.f T ∧
    batch a C ⊵ direct (fun i => batch (m i) ((W i).prod C)) ∧
    (∀ i, (input F α (J+i.val)).prod (W i) ⊵ T) ∧
    y ≤ ∑ i, (m i:ℝ)*b i / br (batch (b i) (input F α (J+i.val)))

namespace Block

theorem arms (p : Block α M) (lo : M ≤ J) : 1/2 < beta α J :=
  beta_gt _ (by exact_mod_cast p.large.trans lo)

end Block
end BorderRank.Tracking
