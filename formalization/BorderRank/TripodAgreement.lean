import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common agreement estimate in Appendices A and J

We choose one column at a time. The average over the new column is
computed by translating a single entry through all alphabet symbols.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace BorderRank.Tripod
open Finset

variable {Q J : ℕ} [NeZero Q]

def agreements (n : ℕ) (w : ℕ → Fin J → Fin Q) (i j : Fin J) : ℕ :=
  ∑ t ∈ range n, if w t i = w t j then 1 else 0

def offSum (f : Fin J → Fin J → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

theorem offSum_le {f g : Fin J → Fin J → ℝ}
    (h : ∀ i j, i ≠ j → f i j ≤ g i j) : offSum f ≤ offSum g := by
  unfold offSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · simp [e]
  · simpa [e] using h i j e

theorem offSum_mul (f : Fin J → Fin J → ℝ) (c : ℝ) :
    offSum (fun i j => f i j * c) = offSum f * c := by
  simp [offSum, Finset.sum_mul, ite_mul]

private theorem average_entry (i j : Fin J) (ne : i ≠ j) (b : ℝ) :
    ∑ w : Fin J → Fin Q, (if w i = w j then b else 1) =
        ∑ _ : Fin J → Fin Q, (1 + (b-1)/Q) := by
  let F : (Fin J → Fin Q) → ℝ := fun w => if w i = w j then b else 1
  let shift := fun s : Fin Q => Equiv.addRight (fun k : Fin J => if k = i then s else 0)
  have inner (w : Fin J → Fin Q) :
      ∑ s, F (shift s w) = Q * (1 + (b-1) / (Q:ℝ)) := by
    calc
      _ = ∑ s : Fin Q, (if w i + s = w j then b else 1 : ℝ) := by
        apply sum_congr rfl
        intro s _
        simp [F,shift,ne.symm]
      _ = ∑ s : Fin Q, (if s = w j then b else 1 : ℝ) :=
        Equiv.sum_comp (Equiv.addLeft (w i)) (fun s => if s = w j then b else 1)
      _ = ∑ s : Fin Q, (1 + if s = w j then b-1 else 0 : ℝ) := by
        apply sum_congr rfl
        intro s _
        split <;> ring
      _ = _ := by
        simp [sum_add_distrib]
        have q : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
        field_simp
  apply mul_left_cancel₀ (show (Q:ℝ) ≠ 0 by exact_mod_cast NeZero.ne Q)
  calc
    _ = ∑ s : Fin Q, ∑ w, F (shift s w) := by
      have aux (s : Fin Q) : (∑ w, F (shift s w)) = ∑ w, F w := Equiv.sum_comp (shift s) F
      simp only [aux,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    _ = _ := by rw [sum_comm]; simp only [inner,mul_sum]

private theorem one_column (Q : ℕ) [NeZero Q] (f : Fin J → Fin J → ℝ) (b : ℝ) :
    ∃ w : Fin J → Fin Q,
      offSum (fun i j => f i j * if w i = w j then b else 1) ≤
        offSum f * (1 + (b-1)/Q) := by
  let avg := (1 + (b-1)/(Q:ℝ))
  have e :
      ∑ w : Fin J → Fin Q, offSum (fun i j => f i j * if w i = w j then b else 1)
        = ∑ _ : Fin J → Fin Q, offSum f * avg := by
    rw [← offSum_mul]
    unfold offSum
    rw [sum_comm, sum_comm (f := fun _ : Fin J → Fin Q => _)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,sum_comm (f := fun _ : Fin J → Fin Q => _)]
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [ite_eq_right hij, ← mul_sum]
      rw [average_entry i j hij b]
  obtain ⟨w,_,h⟩ := exists_le_of_sum_le univ_nonempty e.le
  exact ⟨w,h⟩

theorem agreement_bound (Q J n : ℕ) [NeZero Q] (b : ℝ) (hb : 1 ≤ b) :
    ∃ w : ℕ → Fin J → Fin Q, offSum (fun i j => b ^ agreements n w i j) ≤
        (J:ℝ)^2 * (1+(b-1)/Q)^n := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0,?_⟩
    calc
      _ ≤ ∑ _ : Fin J, ∑ _ : Fin J, (1:ℝ) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : i = j <;> simp [agreements,h]
      _ = _ := by simp [pow_two]
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := one_column Q (fun i j => b ^ agreements n w i j) b
    let w' := Function.update w n v
    have grow (i j : Fin J) :
        b ^ agreements (n+1) w' i j =
        b ^ agreements n w i j * if v i = v j then b else 1 := by
      have same : agreements n w' i j = agreements n w i j := by
        refine sum_congr rfl fun k hk => ?_
        rw [show w' k = w k from Function.update_of_ne (ne_of_lt (mem_range.mp hk)) v w]
      unfold agreements at same ⊢
      rw [sum_range_succ,same,pow_add,show w' n = v from Function.update_self n v w]
      split <;> simp
    refine ⟨w',?_⟩
    simp only [grow]
    rw [pow_succ _ n,← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right hw
      (add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg _))))

end BorderRank.Tripod
