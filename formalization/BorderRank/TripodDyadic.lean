import BorderRank.Tripod

/-! Choosing nested partitions of the common input batch by dyadic
padding. A product of all padded multiplicities works even if the
family is empty and obviates choosing a maximum. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Finset
variable {n : ℕ}

theorem dyadic (r : ℕ) (h : 0 < r) : ∃ t : ℕ, r ≤ 2^t ∧ 2^t < 2*r := by
  have ex : ∃ t : ℕ, r ≤ 2^t := ⟨r,(Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_zero]; omega
  | succ t =>
    have a := Nat.find_min ex (show t < Nat.find ex by omega)
    rw [pow_succ]
    omega

theorem common_batch (r : Fin n → ℕ) (p : ∀ i, 0 < r i) :
    ∃ (R : ℕ) (b l : Fin n → ℕ), 0 < R ∧
      (∀ i, r i ≤ b i) ∧ (∀ i, b i < 2*r i) ∧ (∀ i, 0 < l i) ∧
      (∀ i, R = b i * l i) ∧ (∀ i j, l i ≤ l j → l i ∣ l j) := by
  choose t le lt using fun i => dyadic (r i) (p i)
  let S := ∑ i,t i
  have d (i : Fin n) : t i ≤ S := single_le_sum (fun j _ => Nat.zero_le (t j)) (mem_univ i)
  refine ⟨2^S,fun i => 2^(t i),fun i => 2^(S-t i),by positivity,
    le,lt,fun i => by positivity,fun i => ?_,fun i j a => ?_⟩
  · rw [← pow_add,Nat.add_sub_of_le (d i)]
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp a)

theorem common_prefix {l : Fin n → ℕ} (p : ∀ i, 0 < l i)
    (d : ∀ i j, l i ≤ l j → l i ∣ l j) (i j k : Fin n) :
    ∃ a : ℕ, 0 < a ∧ a ∣ l i ∧ a ∣ l j ∧ a ∣ l k ∧ (a=l i ∨ a=l j ∨ a=l k) := by
  let a := min (l i) (min (l j) (l k))
  have e : a=l i ∨ a=l j ∨ a=l k := by dsimp [a]; omega
  obtain ⟨u,h,rfl'⟩ : ∃ u, 0 < l u ∧ a = l u := by
    rcases e with e|e|e
    · exact ⟨i,p i,e⟩
    · exact ⟨j,p j,e⟩
    exact ⟨k,p k,e⟩
  refine ⟨l u,h,d u i ?_,d u j ?_,d u k ?_,by rwa [← rfl']⟩
  all_goals dsimp [a] at rfl'; omega

theorem unpad {r b l : Fin n → ℕ} {R : ℕ} {q : Fin n → ℝ} {f : ℝ}
    (p : ∀ i, 0 < r i) (pq : ∀ i, 0 < q i) (pf : 0 < f) (pr : 0 < R)
    (less : ∀ i, b i < 2*r i) (eq : ∀ i, R = b i * l i)
    (cost : ∑ i, (l i : ℝ) * q i ≤ 2*(R*f)) :
    ∑ i, q i/(r i * f) ≤ 4 := by
  have pr' : 0 < (R:ℝ) := by exact_mod_cast pr
  apply le_of_mul_le_mul_left _ (show 0 < R*f by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ i, 2 * ((l i : ℝ)*q i) := by
      refine sum_le_sum fun i _ => ?_
      have ri : 0 < (r i : ℝ) := by exact_mod_cast p i
      have qi := pq i
      have bi : (b i:ℝ) ≤ 2*r i := by exact_mod_cast (less i).le
      rw [eq i,Nat.cast_mul]
      calc
        _ ≤ (2*(r i:ℝ)*l i*f) * (q i / (r i*f)) := by gcongr
        _ = _ := by field_simp
    _ ≤ _ := by rw [← mul_sum]; linarith only [cost]

end BorderRank.Tripod.Sharing
