import BorderRank.Steering

/-!
# Three-way rounding and bounded discrepancy

Use a greedy schedule. At position k+1 choose any leg whose current
count is less than its target at k+1. Counts always stay strictly
below target plus one. There are three legs, so each is also above
target minus two. If the final targets are integral this meets them
exactly. The construction avoids sorting and special cases for ties.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Targets
open Finset

abbrev Counts := Fin 3 → ℕ
abbrev Plan := List (Fin 3)

def Discrepancy (l : Plan) (z : Triple) (D : ℝ) : Prop :=
  ∀ k ≤ l.length, ∀ i, |((l.take k).count i : ℝ) - k*z i| ≤ D

theorem total_count (l : Plan) : ∑ i : Fin 3, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons,sum_add_distrib,ih]

theorem real_count (l : Plan) : ∑ i : Fin 3, (l.count i : ℝ) = l.length := by
  exact_mod_cast total_count l

theorem greedy {z : Triple} (hz : ∀ i, 0 ≤ z i) (ht : ∑ i, z i = 1) (n : ℕ) :
    ∃ l : Plan, l.length = n ∧
      ∀ k ≤ n, ∀ i, ((l.take k).count i : ℝ) < k*z i + 1 := by
  induction n with
  | zero =>
    exact ⟨[],rfl,fun k hk i => by simp [show k = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨l,hl,h⟩ := ih
    have hlt : ∑ i : Fin 3, (l.count i : ℝ) < ∑ i : Fin 3, ((n:ℝ)+1)*z i := by
      rw [real_count,hl,← mul_sum,ht,mul_one]
      linarith
    obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt hlt
    refine ⟨l++[j],by simp [hl],?_⟩
    intro k hk i
    by_cases hkn : k ≤ n
    · rw [List.take_append_of_le_length (by omega : k ≤ l.length)]
      exact h k hkn i
    · have he : k = n+1 := by omega
      rw [List.take_of_length_le (by simp [hl,he]),he,Nat.cast_succ,List.count_append]
      have hold := h n le_rfl i
      rw [← hl,List.take_length,hl] at hold
      by_cases hji : j = i
      · subst i
        simpa using hj
      · rw [List.count_cons_of_ne hji]
        simp only [List.count_nil,add_zero]
        linarith [hz i]

theorem lower {z : Triple} (ht : ∑ i, z i = 1) {l : Plan} {k : ℕ}
    (hk : k ≤ l.length) (h : ∀ i, ((l.take k).count i : ℝ) < k*z i+1) (i : Fin 3) :
    |((l.take k).count i : ℝ) - k*z i| ≤ 2 := by
  have hh := real_count (l.take k)
  rw [List.length_take,min_eq_left hk,Fin.sum_univ_three] at hh
  rw [Fin.sum_univ_three] at ht
  have hs := congrArg (fun t => (k:ℝ)*t) ht
  rw [abs_le]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl <;> constructor <;> linarith only [hs,hh,h 0,h 1,h 2]

/-- Rounding the prescribed cumulative counts at a mesh boundary. -/
theorem round {v : Triple} (hv : ∀ i, 0 ≤ v i)
    {n : ℕ} (ht : ∑ i, v i = n) :
    ∃ m : Counts, (∑ i, m i) = n ∧ ∀ i, |(m i:ℝ)-v i| ≤ 2 := by
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0,by simp,fun i => ?_⟩
    have h₁ := single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)
    rw [Nat.cast_zero] at ht
    have h₂ : v i = 0 := by linarith [hv i]
    simp [h₂]
  have hp : (0:ℝ) < n := by positivity
  let z := fun i => (n:ℝ)⁻¹ * v i
  have h₁ : ∑ i, z i = 1 := by
    rw [show (∑ i, z i) = (n:ℝ)⁻¹ * ∑ i, v i by rw [mul_sum],ht,inv_mul_cancel₀ hp.ne']
  obtain ⟨l,hl,h⟩ := greedy (z := z) (fun i => mul_nonneg (by positivity) (hv i)) h₁ n
  refine ⟨fun i => l.count i,(total_count l).trans hl,fun i => ?_⟩
  have hi := lower h₁ hl.ge (h n le_rfl) i
  rw [List.take_of_length_le hl.le] at hi
  simpa only [z,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] using hi

/-- Ordering an exactly prescribed number of decrements of each leg. -/
theorem exact_plan {n : ℕ} (hn : 1 ≤ n) {m : Counts} (hm : ∑ i, m i = n)
    {z : Triple} {D : ℝ} (he : ∀ i, |(m i:ℝ)-n*z i| ≤ D) :
    ∃ l : Plan, l.length = n ∧ (∀ i, l.count i = m i) ∧ Discrepancy l z (2+D) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let u := fun i => (n:ℝ)⁻¹ * (m i:ℝ)
  have hu : ∑ i, u i = 1 := by
    rw [show (∑ i, u i) = (n:ℝ)⁻¹ * ∑ i, (m i:ℝ) by rw [mul_sum],← Nat.cast_sum,
      hm,inv_mul_cancel₀ hp.ne']
  obtain ⟨l,hl,h⟩ := greedy (z := u) (fun i => by unfold u; positivity) hu n
  have hle (i : Fin 3) (_ : i ∈ univ) : l.count i ≤ m i := by
    have hi := h n le_rfl i
    rw [List.take_of_length_le hl.le] at hi
    simp only [u,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hi
    exact Nat.le_of_lt_succ (by exact_mod_cast hi)
  have hsum : (∑ i : Fin 3, l.count i) = ∑ i, m i := by rw [total_count,hl,hm]
  refine ⟨l,hl,fun i => (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i),?_⟩
  intro k hk i
  have h₁ := lower hu hk (h k (hk.trans hl.le)) i
  have h₂ : |(k:ℝ)*u i - k*z i| ≤ D := by
    rw [show (k:ℝ)*u i - k*z i = ((k:ℝ)/n)*((m i:ℝ)-n*z i) by unfold u;field_simp,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/n)]
    apply le_trans _ (he i)
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr
      (Nat.cast_le.mpr (hk.trans hl.le)))
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- Difference of rounded cumulative gains at adjacent halving boundaries.
The mesh refines by factor R ≤ 4. A two-unit tolerance in the unrounded
difference includes the error in fixing the total at the first halving. -/
theorem adjacent {R n : ℕ} (hR : R ≤ 4) (hn : 1 ≤ n)
    {a b : Counts} (ht : (∑ i, b i) = R*(∑ i, a i)+n)
    {u v z : Triple}
    (ha : ∀ i, |(a i:ℝ)-u i| ≤ 2) (hb : ∀ i, |(b i:ℝ)-v i| ≤ 2)
    (hinc : ∀ i, |v i - R*u i - n*z i| ≤ 2)
    (hz : ∀ i, 12 ≤ (n:ℝ)*z i) :
    ∃ l : Plan, l.length = n ∧
      (∀ i, R*a i + l.count i = b i) ∧ Discrepancy l z 14 := by
  let m := fun i => b i-R*a i
  have h₁ (i : Fin 3) : |(b i:ℝ) - R*(a i:ℝ) - n*z i| ≤ 12 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ha i)
    have h₃ : (R:ℝ) ≤ 4 := by exact_mod_cast hR
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) R),h₃,abs_le.mp (hb i),
      abs_le.mp (hinc i)]
  have h₂ (i : Fin 3) : R*a i ≤ b i := by
    have : (R:ℝ)*(a i:ℝ) ≤ b i := by linarith [abs_le.mp (h₁ i),hz i]
    exact_mod_cast this
  have h₃ (i : Fin 3) : R*a i + m i = b i := Nat.add_sub_of_le (h₂ i)
  have hm : ∑ i, m i = n := by
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => h₃ i)
    rw [sum_add_distrib,← mul_sum,ht] at hh
    omega
  have h₄ (i : Fin 3) : |(m i:ℝ)-n*z i| ≤ 12 := by
    rw [show m i = b i-R*a i by rfl,Nat.cast_sub (h₂ i),Nat.cast_mul]
    exact h₁ i
  obtain ⟨l,hl,hc,hd⟩ := exact_plan hn hm h₄
  exact ⟨l,hl,fun i => by rw [hc,h₃],by norm_num at hd; exact hd⟩

/-- Both half lists give each endpoint a positive fraction of slots.
The first half has exactly k of the 2k moves. -/
theorem occupancy {l : Plan} {z : Triple} {k : ℕ} (hl : l.length = 2*k)
    (hd : Discrepancy l z 14) {c : ℝ}
    (hc : ∀ i, c ≤ z i) (hk : 56 ≤ (k:ℝ)*c) (i : Fin 3) :
    k*c/2 ≤ ((l.take k).count i:ℝ) ∧ k*c/2 ≤ ((l.drop k).count i:ℝ) := by
  have h₁ := abs_le.mp (hd k (by omega) i)
  have h₂ := abs_le.mp (hd l.length le_rfl i)
  rw [List.take_length,hl,Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ : ((l.take k).count i:ℝ) + ((l.drop k).count i:ℝ) = (l.count i:ℝ) := by
    rw [← Nat.cast_add,← List.count_append,List.take_append_drop]
  have h₄ := mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg (α := ℝ) k)
  constructor <;> linarith

end BorderRank.Steering.Targets
