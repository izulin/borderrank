import BorderRank.TripodControl

/-! Low-intersection subsets and the reindexing of each row of the
register. Each shift picks one position per block. After the choice of
two different shifts, the unmarked picked positions of the first are
ordinary positions of the second. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Moving
open Finset
open scoped Classical
variable {B Q J D : ℕ}

abbrev Old (B Q : ℕ) := Fin (B*Q-B)
abbrev Slot (B Q : ℕ) := Fin B ⊕ Old B Q
abbrev Select (B D : ℕ) := Fin D ⊕ Fin (B-D)
abbrev Row (B Q D : ℕ) := Select B D ⊕ Old B Q
abbrev Grid (B Q : ℕ) := Fin B × Fin Q

structure Family (B Q J D : ℕ) where
  slot : Fin J → (Slot B Q ≃ Grid B Q)
  pick : Fin J → Fin J → (Select B D ≃ Fin B)
  free : ∀ i j, i ≠ j → ∀ k b, slot i (.inl (pick i j (.inr k))) ≠ slot j (.inl b)

theorem layout (r : Fin B → Fin Q) :
    ∃ e : Slot B Q ≃ Grid B Q, ∀ i, e (.inl i) = (i,r i) := by
  let f : Fin B → Grid B Q := fun i => (i,r i)
  let a := Equiv.ofInjective f (fun i j e => congrArg Prod.fst e)
  have card : Fintype.card {x // x ∉ Set.range f} = B*Q-B := by
    rw [Fintype.card_subtype_compl,← Fintype.card_congr a]
    simp [Grid]
  let t := (Fintype.equivFinOfCardEq card).symm
  exact ⟨(Equiv.sumCongr a t).trans (Equiv.sumCompl (· ∈ Set.range f)),fun _ => rfl⟩

theorem mark (s : Finset (Fin B)) (h : s.card ≤ D) (d : D ≤ B) :
    ∃ e : Select B D ≃ Fin B, ∀ k, e (.inr k) ∉ s := by
  obtain ⟨u,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ s) h (by simpa using d)
  have a : Fintype.card {i // i ∈ u} = D := by simpa using size
  have b : Fintype.card {i // i ∉ u} = B-D := by rw [Fintype.card_subtype_compl,a,Fintype.card_fin]
  let x := (Fintype.equivFinOfCardEq a).symm
  let y := (Fintype.equivFinOfCardEq b).symm
  exact ⟨(Equiv.sumCongr x y).trans (Equiv.sumCompl (· ∈ u)),fun k hk => (y k).property (sub hk)⟩

theorem agreement_each {w : ℕ → Fin J → Fin Q}
    (h : offSum (fun i j => (2:ℝ)^agreements B w i j) ≤ (2:ℝ)^D)
    {i j : Fin J} (ne : i ≠ j) :
    (univ.filter fun k : Fin B => w k.val i = w k.val j).card ≤ D := by
  have a : agreements B w i j = (univ.filter fun k : Fin B => w k.val i = w k.val j).card := by
    unfold agreements
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [sum_boole,Nat.cast_id]
  rw [← a]
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  refine le_trans ?_ h
  unfold offSum
  refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun t _ => ?_) (mem_univ i))
  · refine le_trans ?_ (single_le_sum (fun k _ => ?_) (mem_univ j))
    · simp [ne]
    split <;> positivity
  split <;> positivity

theorem family (q : 0 < Q) (d : D ≤ B)
    (agreement : (J:ℝ)^2 * (1+1/(Q:ℝ))^B ≤ (2:ℝ)^D) :
    Nonempty (Family B Q J D) := by
  let : NeZero Q := ⟨q.ne'⟩
  obtain ⟨w,h⟩ := agreement_bound Q J B 2 (by norm_num)
  norm_num at h
  rw [one_div] at agreement
  have bound := h.trans agreement
  choose p hp using fun i => layout (fun k : Fin B => w k.val i)
  have ex (i j : Fin J) : ∃ e : Select B D ≃ Fin B,
      i ≠ j → ∀ k b, p i (.inl (e (.inr k))) ≠ p j (.inl b) := by
    by_cases ne : i = j
    · obtain ⟨e,_⟩ := mark (∅ : Finset (Fin B)) (by simp : (∅ : Finset (Fin B)).card ≤ D) d
      exact ⟨e,fun t => (t ne).elim⟩
    obtain ⟨e,he⟩ := mark _ (agreement_each bound ne) d
    refine ⟨e,fun _ k b eq => ?_⟩
    rw [hp,hp] at eq
    obtain ⟨rfl',eq'⟩ := Prod.mk.inj eq
    subst b
    exact he k (mem_filter.mpr ⟨mem_univ _,eq'⟩)
  choose pick free using ex
  exact ⟨⟨p,pick,free⟩⟩

namespace Family
variable (F : Family B Q J D) (i j : Fin J)

def layout : Row B Q D ≃ Grid B Q :=
  (Equiv.sumCongr (F.pick i j) (Equiv.refl _)).trans (F.slot i)
def link : Row B Q D ≃ Slot B Q := (F.layout i j).trans (F.slot j).symm

theorem unmarked (ne : i ≠ j) (k : Fin (B-D)) (b : Fin B) :
    F.link i j (.inl (.inr k)) ≠ .inl b := by
  intro e
  apply F.free i j ne k b
  exact ((F.slot j).symm_apply_eq.mp e)

end Family
end BorderRank.Tripod.Moving
