import BorderRank.SteeringMesh

/-! Uniform summation over all stages. The elapsed and remaining numbers
of halvings bound the two contributions to the loss separately. -/
noncomputable section
namespace BorderRank.Steering.Clock
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 700000

def err (R D : ℕ) :=
  1 / (mesh D : ℝ) + mesh D / (R:ℝ)^13 + (1 + (mesh D:ℝ)) / (D:ℝ)^24

theorem err_le {D r : ℕ} (d : 10 ≤ D) (dr : D ≤ r) : err r D ≤ 6 / (D:ℝ)^2 := by
  have a : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have t : (mesh D:ℝ) ≤ 2 * (D:ℝ)^6 := by exact_mod_cast mesh_le d
  have m : (D:ℝ)^6 ≤ mesh D := by exact_mod_cast mesh_ge D
  have dp : (0:ℝ) < D := by linarith
  have h : (0:ℝ) < r := dp.trans_le (by exact_mod_cast dr)
  have r' : (D:ℝ) ≤ r := by exact_mod_cast dr
  have l : (1:ℝ)/mesh D ≤ 1/(D:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ a (by decide : 2 ≤ 6)).trans m)
  have b : (mesh D:ℝ) / (r:ℝ)^13 ≤ 2/(D:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have e := (pow_le_pow_right₀ a (by decide : 8 ≤ 13)).trans (pow_le_pow_left₀ dp.le r' 13)
    nlinarith [mul_le_mul_of_nonneg_right t (pow_nonneg dp.le 2)]
  have c : (1+(mesh D:ℝ))/(D:ℝ)^24 ≤ 3/(D:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have e := pow_le_pow_right₀ a (by decide : 8 ≤ 24)
    have f := pow_le_pow_right₀ a (by decide : 2 ≤ 24)
    linarith [mul_le_mul_of_nonneg_right t (pow_nonneg dp.le 2)]
  unfold err
  calc
    _ ≤ 1/(D:ℝ)^2 + 2/(D:ℝ)^2 + 3/(D:ℝ)^2 := add_le_add (add_le_add l b) c
    _ = _ := by ring

theorem inverse_sum (n : ℕ) :
    ∑ j ∈ range n, 1/((j:ℝ)+1)^2 ≤ 2 := by
  suffices ∑ j ∈ range n, 1/((j:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) by
    exact this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply le_trans (add_le_add ih (le_refl _))
    field_simp
    linarith

theorem sum_budget {n d : ℕ} (r : ℕ → ℕ) (hd : 10 ≤ d)
    (hr : ∀ j < n, 10 ≤ r j ∧ n-j ≤ 4*r j) :
    ∑ j ∈ range n, 6/((min (d+j) (r j):ℕ):ℝ)^2 ≤ 204 := by
  let g := fun i : ℕ => 1/((i:ℝ)+1)^2
  have c : ∑ j ∈ range n, g (n-1-j) ≤ 2 := by
    rw [sum_range_reflect g]
    exact inverse_sum n
  have b : ∑ j ∈ range n, g j ≤ 2 := inverse_sum n
  apply le_trans (b := ∑ j ∈ range n, (6*g j + 96*g (n-1-j)))
  · apply sum_le_sum
    intro j hj
    have jn := mem_range.mp hj
    obtain ⟨a,v⟩ := hr j jn
    unfold g
    rcases le_total (d+j) (r j) with q | q
    · rw [min_eq_left q]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j+1 ≤ d+j by omega)) _)
    · rw [min_eq_right q]
      apply le_add_of_nonneg_of_le (by positivity)
      rw [← mul_div_assoc,mul_one]
      have h : ((n-1-j:ℕ):ℝ)+1 ≤ 4*(r j:ℝ) := by exact_mod_cast (by omega : n-1-j+1 ≤ 4*r j)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_left₀ (by positivity) h 2]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith

theorem sum_loss {n d : ℕ} (r : ℕ → ℕ) (hd : 10 ≤ d)
    (hr : ∀ j < n, 10 ≤ r j ∧ n-j ≤ 4*r j) :
    ∑ j ∈ range n, err (r j) (min (d+j) (r j)) ≤ 204 := by
  apply le_trans _ (sum_budget r hd hr)
  exact sum_le_sum fun j hj => err_le (by have := (hr j (mem_range.mp hj)).1; omega) (min_le_right _ _)

theorem round_sum {n d R₀ : ℕ} (r : ℕ → ℕ) (hd : 10 ≤ d)
    (hr : ∀ j < n, 10 ≤ r j ∧ n-j ≤ 4*r j) (hp : 1 ≤ R₀) (h : ∀ j < n, R₀ ≤ r j) :
    ∑ j ∈ range n, (mesh (min (d+j) (r j)):ℝ)/(r j:ℝ)^13 ≤ 204/(R₀:ℝ) := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_trans _ (sum_budget r hd hr)
  apply sum_le_sum
  intro j hj
  have jq := mem_range.mp hj
  have a := (hr j jq).1
  let D := min (d+j) (r j)
  have l : 10 ≤ D := by unfold D; omega
  have e : D ≤ r j := min_le_right _ _
  have b : (0:ℝ) < r j := by positivity
  have f : (0:ℝ) < D := by positivity
  have q : (mesh D:ℝ) ≤ 2 * (D:ℝ)^6 := by exact_mod_cast mesh_le l
  have g : (D:ℝ)^2 ≤ (r j:ℝ)^2 := by gcongr
  have k : (R₀:ℝ) ≤ r j := by exact_mod_cast h j jq
  change (mesh D:ℝ) / (r j:ℝ)^13 * R₀ ≤ 6 / (D:ℝ)^2
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have q' := q.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ f.le (show (D:ℝ) ≤ r j by exact_mod_cast e) 6) (by norm_num))
  have s := mul_le_mul (mul_le_mul q' k (by positivity) (by positivity)) g (by positivity) (by positivity)
  have t := pow_le_pow_right₀ (show (1:ℝ) ≤ r j by exact_mod_cast (show 1 ≤ r j by omega))
    (by decide : 9 ≤ 13)
  linarith [pow_nonneg b.le 9]

end BorderRank.Steering.Clock
