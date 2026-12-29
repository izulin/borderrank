import BorderRank.Available
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # One infinite witness field in each characteristic -/
noncomputable section
namespace BorderRank
open Tripod
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]

theorem available_of (hq : AtContacts ℚ)
    (hp : ∀ p : ℕ, ∀ [Fact p.Prime], AtContacts (AlgebraicClosure (ZMod p))) : Available := by
  intro p h
  rcases h with rfl|h
  · exact ⟨ℚ,inferInstance,inferInstance,inferInstance,hq.geometry⟩
  have : Fact p.Prime := ⟨h⟩
  exact ⟨AlgebraicClosure (ZMod p),inferInstance,inferInstance,inferInstance,(hp p).geometry⟩

/-- Geometric border rank over any base field, including a finite field. -/
def borderRank (A : Tensor K) : ℕ := geometricRank (algebraMap K (AlgebraicClosure K)) A

theorem borderRank_le_rank (A : Tensor K) : borderRank A ≤ rank A :=
  geometric_le_rank _ _

theorem borderRank_mm (K : Type u) [Field K] (a b c : ℕ) :
    borderRank (mm K a b c) = br (mm (AlgebraicClosure K) a b c) := by
  rw [borderRank,geometricRank,mm_over]

theorem borderRank_batch (K : Type u) [Field K] (r a b c : ℕ) :
    borderRank (batch r (mm K a b c)) = br (batch r (mm (AlgebraicClosure K) a b c)) := by
  rw [borderRank,geometricRank,batch_over,mm_over]

end BorderRank
