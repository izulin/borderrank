import BorderRank.TripodMarks

/-! The inputs seen by a mixed summand. An inner X site computes one
joint map. Each inner Y,Z site computes a fixed number of independent
ordinary maps. The tips receive the remaining ordinary inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Moving
open Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {B Q J D R : ℕ} {V H : Type}

def joint : Row B Q D → Bool
  | .inl _ => true
  | .inr _ => false

def plain : Row B Q D → Bool
  | .inl (.inr _) => true
  | _ => false

abbrev Output (B Q : ℕ) (H V : Type) := H × (Old B Q → V)

def arm (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K)
    (v : Output B Q H V) (u : Slot B Q → Fin R) : K :=
  p v.1 (fun b => u (.inl b)) * ∏ k,t (v.2 k) (u (.inr k))

namespace Family
variable (F : Family B Q J D) (i : Fin J)

def left (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K)
    (j : Fin J) (u : Row B Q D → Fin R) (v : Fin J × Output B Q H V) :=
  if v.1 = i then - arm t p v.2 (u ∘ (Equiv.sumCongr (F.pick i j) (Equiv.refl _)).symm)
  else 0

def right (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K)
    (j : Fin J) (u : Row B Q D → Fin R) (v : Fin J × Output B Q H V) :=
  if v.1 = j ∧ i ≠ j then arm t p v.2 (u ∘ (F.link i j).symm) else 0

theorem left_local [Fintype H] (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K) :
    Local H joint false (F.left i t p) := by
  refine ⟨fun j u m => p m (fun b => u (.inl ((F.pick i j).symm b))),
    fun _ u m v => if v.1 = i then point v.2.1 m * (-(∏ k,t (v.2.2 k) (u (.inr k)))) else 0,
    ?_,?_,?_⟩
  · intro j u w same
    have eq (b) := same (.inl b) rfl
    simp only [eq]
  · intro j k u w _ same
    have eq (b) := same (.inr b) rfl
    simp only [eq]
  intro j u v
  by_cases h : v.1 = i
  · simp [left,h,arm,point,ite_mul,mul_ite]
  simp [left,h]

theorem tags {j : Fin J} (ne : i ≠ j) :
    ∃ f : Fin (B-D) → Old B Q, Function.Injective f ∧
      ∀ k, F.link i j (.inl (.inr k)) = .inr (f k) := by
  have ex (k : Fin (B-D)) : ∃ x, F.link i j (.inl (.inr k)) = .inr x := by
    cases e : F.link i j (.inl (.inr k)) with
    | inl b => exact (F.unmarked i j ne k b e).elim
    | inr x => exact ⟨x,rfl⟩
  choose f hf using ex
  refine ⟨f,fun a b eq => ?_,hf⟩
  have e : F.link i j (.inl (.inr a)) = F.link i j (.inl (.inr b)) := by rw [hf,hf,eq]
  simpa using (F.link i j).injective e

variable [Fintype V]

theorem right_one (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K) (j : Fin J) :
    ∃ (inside : (Row B Q D → Fin R) → (Fin (B-D) → V) → K)
      (outside : (Row B Q D → Fin R) → (Fin (B-D) → V) → Fin J × Output B Q H V → K),
      (∀ u w, (∀ x, plain x = true → u x = w x) → inside u = inside w) ∧
      (∀ u w, (∀ x, plain x = false → u x = w x) → outside u = outside w) ∧
      ∀ u v, F.right i t p j u v = ∑ m, inside u m * outside u m v := by
  by_cases ne : i = j
  · refine ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
    simp [right,ne]
  obtain ⟨f,inj,tag⟩ := F.tags i ne
  let S := univ.image f
  let E := F.link i j
  have outside (x : Slot B Q) (hx : ∀ k, x ≠ .inr (f k)) : plain (E.symm x) = false := by
    cases e : E.symm x with
    | inr b => rfl
    | inl c =>
      cases c with
      | inl b => rfl
      | inr k =>
        apply (hx k _).elim
        exact (E.symm_apply_eq.mp e).trans (tag k)
  refine ⟨fun u m => ∏ k,t (m k) (u (.inl (.inr k))),
    fun u m v => if v.1 = j then point (v.2.2 ∘ f) m *
      (p v.2.1 (fun b => u (E.symm (.inl b))) *
        ∏ k ∈ Sᶜ,t (v.2.2 k) (u (E.symm (.inr k)))) else 0,
    ?_,?_,?_⟩
  · intro u w same
    have eq (k) := same (.inl (.inr k)) rfl
    simp only [eq]
  · intro u w same
    have eq (b) := same _ (outside (.inl b) (by simp))
    have ext (v : Old B Q → V) :
        ∏ k ∈ Sᶜ,t (v k) (u (E.symm (.inr k))) =
        ∏ k ∈ Sᶜ,t (v k) (w (E.symm (.inr k))) := by
      refine prod_congr rfl fun k hk => ?_
      have a : k ∉ S := mem_compl.mp hk
      rw [same _ (outside (.inr k) ?_)]
      intro c e
      exact a (mem_image.mpr ⟨c,mem_univ _,(Sum.inr.inj e).symm⟩)
    simp only [eq,ext]
  intro u v
  by_cases g : v.1 = j
  · have e (k) : E.symm (.inr (f k)) = .inl (.inr k) := E.symm_apply_eq.mpr (tag k).symm
    let m := v.2.2 ∘ f
    rw [sum_eq_single m]
    · simp only [right,g,ne,ne_eq,not_false_eq_true,and_self,ite_true,
        show point (K:=K) (v.2.2 ∘ f) m = 1 by simp [point,m],one_mul]
      unfold arm
      change p v.2.1 (fun b => u (E.symm (.inl b))) *
        (∏ k,t (v.2.2 k) (u (E.symm (.inr k)))) = _
      rw [← prod_mul_prod_compl S]
      unfold S
      rw [prod_image inj.injOn]
      simp only [e,m,Function.comp_apply]
      ring
    · intro m' _ hm
      simp [point,show m' ≠ v.2.2 ∘ f from hm]
    simp
  simp [right,g]

theorem right_local (t : V → Fin R → K) (p : H → (Fin B → Fin R) → K) :
    Local (Fin (B-D) → V) plain true (F.right i t p) := by
  choose ins out hi ho val using F.right_one i t p
  refine ⟨ins,out,hi,?_,val⟩
  intro j k u w eq same
  rw [eq rfl]
  exact ho k u w same

end Family
end BorderRank.Tripod.Moving
