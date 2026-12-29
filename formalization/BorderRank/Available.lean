import BorderRank.TripodLi
import BorderRank.TripodExponent
import BorderRank.TripodGap
import BorderRank.Characteristic
import BorderRank.ScalarExtension

/-! # Reducing the geometric input to one field per characteristic

The exponent and the semidirect sum law follow here from tensor
constructions. Only contact spectra and their multisite calculus enter
the field-by-field input. Integral tensors, including arbitrary batches,
have the same geometric border rank in every extension of the given
characteristic. -/
noncomputable section
namespace BorderRank
open Tripod
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

def geometryOf [Infinite K] (point : ∀ h : Arms, Contact K h)
    (site : ∀ h : Arms, Cycle.Atlas (point h)) : Geometry K :=
  ⟨rectangular_exponent K,point,site,fun h => (point h).semidirect⟩

def AtContacts (K : Type u) [Field K] : Prop :=
  ∀ h : Arms, ∃ s : Contact K h, Nonempty (Cycle.Atlas s) ∧ Moving.Control s

theorem AtContacts.geometry [Infinite K] (H : AtContacts K) :
    ∃ G : Geometry K, ∀ h, Moving.Control (G.point h) := by
  choose point hp using H
  exact ⟨geometryOf point (fun h => Classical.choice (hp h).1),fun h => (hp h).2⟩

def Available : Prop :=
  ∀ p : ℕ, p = 0 ∨ p.Prime →
    ∃ (L : Type) (_ : Field L) (_ : Infinite L) (_ : CharP L p),
      ∃ G : Geometry L, ∀ h, Moving.Control (G.point h)

theorem Available.atField (av : Available) (K : Type u) [Field K] :
    ∃ (L : Type) (_ : Field L) (_ : Infinite L), ringChar K = ringChar L ∧
      ∃ G : Geometry L, ∀ h, Moving.Control (G.point h) := by
  obtain ⟨L,f,i,h,g⟩ := av (ringChar K) (CharP.char_is_prime_or_zero K (ringChar K)).symm
  exact ⟨L,f,i,(ringChar.eq L _).symm,g⟩

namespace Characteristic

def family (r a b c : ℕ) : Format := (batch r (mm ℚ a b c)).shape

def coefficients (r a b c : ℕ) :
    (family r a b c).X → (family r a b c).Y → (family r a b c).Z → ℕ :=
  fun i j k => (if i.1 = j.1 ∧ j.1 = k.1 then 1 else 0) * integral a b c i.2 j.2 k.2

theorem family_eq (R : Type*) [Field R] (r a b c : ℕ) :
    (⟨family r a b c,fun i j k => (coefficients r a b c i j k:R)⟩ : Tensor R) =
      batch r (mm R a b c) := by
  apply congrArg (Tensor.mk (family r a b c))
  funext i j k
  simp [coefficients,integral,unitTensor]

theorem batches_le [Infinite K] (h : ringChar K = ringChar L) (r a b c : ℕ) :
    br (batch r (mm K a b c)) ≤ br (batch r (mm L a b c)) := by
  apply br_le
  rw [← family_eq K]
  apply transfer h (coefficients r a b c)
  rw [family_eq L]
  exact realizes _

theorem batches_eq [Infinite K] [Infinite L] (h : ringChar K = ringChar L) (r a b c : ℕ) :
    br (batch r (mm K a b c)) = br (batch r (mm L a b c)) :=
  le_antisymm (batches_le h r a b c) (batches_le h.symm r a b c)

theorem overhead_eq [Infinite K] [Infinite L] (h : ringChar K = ringChar L) :
    overhead K = overhead L := by
  funext j r
  simp only [overhead,cost,square,batches_eq h]

end Characteristic
end BorderRank
