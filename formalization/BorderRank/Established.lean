import BorderRank.NetAtlas
import BorderRank.OAIRational

/-! Unconditional existence of the geometric data used in the finite bounds. -/
noncomputable section
set_option autoImplicit false
namespace BorderRank

theorem contacts (K : Type) [Field K] : AtContacts K := by
  obtain ⟨_,hom,law⟩ := OAI.all_fields K
  exact Net.atContacts hom law

theorem available : Available := available_of (contacts ℚ) (fun _ _ => contacts _)

end BorderRank
