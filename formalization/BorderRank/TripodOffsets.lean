import BorderRank.TripodAssembly

/-! The negative triples of Lemma C.1. The summation is finite and
works with arbitrary nonnegative weights, including the empty list. -/
noncomputable section
namespace BorderRank.Tripod
open Finset
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {n : ℕ}

private def w (i j : Fin n) : ℝ :=
  if j ≤ i then (1/16:ℝ)^(i.val-j.val) else 0

private theorem mass16 (s : Finset (Fin n)) (g : Fin n → ℕ) (h : Set.InjOn g s)
    (lt : ∀ j ∈ s, g j < n) :
    ∑ j ∈ s, (1/16:ℝ)^(g j) ≤ 16/15 := by
  have hsub : s.image g ⊆ range n := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (lt j hj)
  rw [← Finset.sum_image (f := fun i => (1/16:ℝ)^i) h]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans
  have a := geom_sum_mul_neg (1/16:ℝ) n
  linarith [show 0 ≤ (1/16:ℝ)^n by positivity]

private theorem row16 (i : Fin n) : ∑ j, w i j ≤ 16/15 := by
  unfold w
  rw [← sum_filter]
  apply mass16
  · intro j hj k hk eq
    have a := (mem_filter.mp hj).2
    have b := (mem_filter.mp hk).2
    dsimp at eq
    omega
  intro j _
  exact (Nat.sub_le _ _).trans_lt i.isLt

private theorem col16 (i : Fin n) : ∑ j, w j i ≤ 16/15 := by
  unfold w
  rw [← sum_filter]
  apply mass16
  · intro j hj k hk eq
    have a := (mem_filter.mp hj).2
    have b := (mem_filter.mp hk).2
    dsimp at eq
    omega
  intro j _
  exact (Nat.sub_le _ _).trans_lt j.isLt

private theorem wpos (i j : Fin n) : 0 ≤ w i j := by unfold w; split <;> positivity

private theorem part16 (L : Fin n → ℝ) (hl : ∀ i, 0 ≤ L i) :
    (∑ i, ∑ j, ∑ k, L j * w i j * w i k) ≤ (16/15)^2 * ∑ i, L i := by
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ i, L j * w i j * (16/15) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (row16 i) (mul_nonneg (hl j) (wpos i j))
    _ = (L j * (∑ i, w i j)) * (16/15) := by rw [mul_sum,sum_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (col16 j) (hl j)]

theorem offset_sum (L : Fin n → ℝ) (hl : ∀ i, 0 ≤ L i) :
    (∑ i, ∑ j, ∑ k, if j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) then
      (L i + L j + L k) * (1/16 : ℝ)^((i.val-j.val)+(i.val-k.val)) else 0) ≤
      (∑ i,L i)/2 := by
  have a : (∑ i, ∑ j, ∑ k, L i * w i j * w i k) ≤ (16/15)^2 * ∑ i, L i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp_rw [← mul_sum,← sum_mul,← mul_sum]
    have p := sum_nonneg (s := univ) (fun j _ => wpos i j)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (row16 i) 2) (hl i)]
  have b := part16 L hl
  have c : (∑ i, ∑ j, ∑ k, L k * w i j * w i k) ≤ (16/15)^2 * ∑ i, L i := by
    apply le_trans _ b
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have e (i j k : Fin n) :
      (if j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) then
        (L i + L j + L k) * (1/16 : ℝ)^((i.val-j.val)+(i.val-k.val)) else 0)
      = L i*w i j*w i k + L j*w i j*w i k + L k*w i j*w i k -
        (if j = i then if k = i then 3*L i else 0 else 0) := by
    by_cases h : j=i
    · subst j
      by_cases t : k=i
      · subst k; simp [w]; ring
      by_cases p : k ≤ i <;> simp [w,p,t]; ring
    by_cases p : j ≤ i <;> by_cases q : k ≤ i <;> simp [h,w,p,q,pow_add]; ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib]
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  rw [← Finset.mul_sum (a := (3:ℝ))]
  linarith only [a,b,c,sum_nonneg (s := univ) (fun i _ => hl i)]

end BorderRank.Tripod
