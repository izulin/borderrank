import BorderRank.AuxiliaryExist
import BorderRank.Phi

/-! The tagged direct sum and the price of subtracting off-diagonal terms. -/
namespace BorderRank
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
universe u
variable {K : Type u} [Field K] {I : Format}

theorem Spectrum.zero (s : Spectrum K) (I : Format) : s.f ⟨I,0⟩ = 0 := by
  apply le_antisymm _ (s.nonneg _)
  have e : unitTensor K 0 ⊵ ⟨I,0⟩ := by
    refine Deg.exactImage (Contact.nullMap _ _ _) ?_
    funext i j k
    simp [Maps.act,Contact.nullMap]
  simpa only [s.diag,Nat.cast_zero] using s.mono e

theorem Spectrum.add (s : Spectrum K) (u v : Coeff K I) :
    s.f ⟨I,u+v⟩ ≤ s.f ⟨I,u⟩ + s.f ⟨I,v⟩ := by
  rw [← s.sum]
  apply s.mono
  let merge {α : Type} (a : α) := Sum.elim (point (K := K) a) (point (K := K) a)
  refine Deg.exactImage ⟨merge,merge,merge⟩ ?_
  funext i j k
  let T := (⟨I,u⟩ : Tensor K).sum ⟨I,v⟩
  change (∑ x : I.X ⊕ I.X, merge i x * ∑ y : I.Y ⊕ I.Y, merge j y *
    ∑ z : I.Z ⊕ I.Z, merge k z * T.val x y z) = u i j k + v i j k
  simp [Fintype.sum_sum_type,T,Tensor.sum,merge]

theorem Spectrum.sum_le (s : Spectrum K) {α : Type} [Fintype α] (a : α → Coeff K I) :
    s.f ⟨I,∑ i, a i⟩ ≤ ∑ i, s.f ⟨I,a i⟩ := by
  suffices ∀ t : Finset α, s.f ⟨I,∑ i ∈ t, a i⟩ ≤ ∑ i ∈ t, s.f ⟨I,a i⟩ from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [s.zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (s.add _ _).trans (add_le_add (le_refl _) ih)

namespace Tripod
variable {J : ℕ} {h : Arms}

def register (T : Fin J → Fin J → Coeff K I) : Tensor K where
  shape := (unitTensor K J).shape.prod I
  val i j k := if j.1 = k.1 then T i.1 j.1 i.2 j.2 k.2 else 0

def correction (T : Fin J → Fin J → Coeff K I) (a b : Fin J) :
    Coeff K (register T).shape := fun i j k =>
  if i.1 = a then (if j.1 = b then (if k.1 = b ∧ a ≠ b then -T a b i.2 j.2 k.2 else 0) else 0) else 0

theorem correction_price (s : Contact K h) (T : Fin J → Fin J → Coeff K I) (a b : Fin J) :
    s.f ⟨(register T).shape,correction T a b⟩ ≤ if a=b then 0 else s.f ⟨I,T a b⟩ := by
  split
  next he =>
    have eq : correction T a b = 0 := by funext i j k; simp [correction,he]
    rw [eq,s.zero]
  next ne =>
    apply s.mono
    refine Deg.exactImage ⟨fun i l => if i.1 = a then -point i.2 l else 0,
      fun j l => if j.1 = b then point j.2 l else 0,
      fun k l => if k.1 = b then point k.2 l else 0⟩ ?_
    funext i j k
    by_cases x : i.1 = a <;> by_cases y : j.1 = b <;> by_cases z : k.1 = b <;>
      simp [Maps.act,x,y,z,ne,correction,Finset.sum_neg_distrib]

theorem coeff_sum (f : Fin J → Coeff K I) (i j k) :
    (∑ a, f a) i j k = ∑ a, f a i j k := by
  let g : Fin J → I.X → I.Y → I.Z → K := f
  change (∑ a, g a) i j k = ∑ a, g a i j k
  simp only [Finset.sum_apply]

theorem register_lower (s : Contact K h) (T : Fin J → Fin J → Coeff K I)
    (W : Tensor K) (e : ∀ i, (⟨I,T i i⟩ : Tensor K) = W) :
    J*s.f W ≤ s.f (register T) + offSum (fun i j => s.f ⟨I,T i j⟩) := by
  by_cases z : J = 0
  · subst J
    simpa [offSum] using s.nonneg (register T)
  let a : Fin J := ⟨0,Nat.pos_of_ne_zero z⟩
  have ee (i) : T i i = T a a := by
    have E := (e i).trans (e a).symm
    cases Tensor.mk.inj E with
    | intro _ he => exact eq_of_heq he
  rw [← e a,← s.copies]
  have E : (batch J (⟨I,T a a⟩ : Tensor K)).val =
      (register T).val + ∑ i, ∑ j, correction T i j := by
    funext i j k
    have sum (f : Fin J → Coeff K (register T).shape) :
        (∑ a, f a) i j k = ∑ a, f a i j k := by
      exact coeff_sum f i j k
    change _ = (register T).val i j k + (∑ a, ∑ b, correction T a b) i j k
    simp_rw [sum]
    simp only [register,unitTensor,correction]
    simp_rw [← Finset.ite_sum_zero]
    simp
    by_cases q : j.1 = k.1 <;> by_cases v : i.1 = j.1
    · simp [v,q,ee]
    · simp [← q,v]
    · simp [v,q,Ne.symm q]
    · simp [v,q,Ne.symm q]
  have h₁ := s.add (register T).val (∑ i, ∑ j, correction T i j)
  rw [← E] at h₁
  exact h₁.trans (add_le_add (le_refl _) ((s.sum_le _).trans (Finset.sum_le_sum fun i _ =>
    (s.sum_le _).trans (Finset.sum_le_sum fun j _ => correction_price s T i j))))

end Tripod
end
end BorderRank
