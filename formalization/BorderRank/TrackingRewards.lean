import BorderRank.TrackingScan

/-! Summing first-test rewards over translated width grids. Taking
a fixed fraction of every test avoids selecting residue classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Scan
open Real Steering Finset
open scoped Classical
variable {r n b : ℕ} {δ η C : ℝ} {v : Triple}

def weight (i j : ℕ) := 1/((j:ℝ)-i) - 1/((j:ℝ)-i+1)

theorem weight_le {i j : ℕ} (h : i < j) :
    1/(2*((j:ℝ)-i)^2) ≤ weight i j := by
  have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have pp : 0 < (j:ℝ)-i := by linarith
  unfold weight
  field_simp
  linarith

theorem weight_sum (j : ℕ) : (∑ i ∈ range j, weight i j) ≤ 1 := by
  have t : Ico 0 j = range j := by ext;simp
  let g : ℕ → ℝ := fun i => 1/((j:ℝ)-i+1)
  have e (i : ℕ) : weight i j = g (i+1)-g i := by
    unfold weight g
    rw [Nat.cast_succ,show (j:ℝ)-(i+1)+1=j-i by ring]
  simp_rw [← t,e]
  rw [sum_Ico_sub g (Nat.zero_le _)]
  simp [g]; positivity

theorem flip (b : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range b, ∑ j ∈ Ico (i+1) b, f i j =
    ∑ j ∈ range b, ∑ i ∈ range j, f i j := by
  have e (i : ℕ) : Ico (i+1) b = (range b).filter (i < ·) := by ext;simp;omega
  conv_lhs =>
    arg 2
    ext i
    rw [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  rw [← sum_filter]
  have e' : (range b).filter (· < j) = range j := by
    have := mem_range.mp hj
    ext;simp;omega
  rw [e']

theorem fees (q : ℕ → ℝ) (pq : ∀ i < b, 0 ≤ q i) :
    (∑ i ∈ range b, ∑ j ∈ Ico (i+1) b, weight i j * q j) ≤ ∑ j ∈ range b, q j := by
  rw [flip]
  refine sum_le_sum (fun j hj => ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (pq _ (mem_range.mp hj)) (weight_sum _)

variable (T : Finset ℤ) (a : Pattern v r) (m : ℕ → ℕ) (q : ℕ → ℝ)

theorem aggregate
    (pq : ∀ i < b, 0 ≤ q i)
    (p : 0 ≤ η) (ch : η*C ≤ 1/4)
    (f : ℤ → Pay) (s : ℤ → ℕ → Position → Prop)
    (x : Position)
    (good : ∀ i < b, q i / 2 ≤
      (a.law δ (m i) x).expect (fun y => ∑ t ∈ T, f t i y))
    (joint : ∀ i j, i < j → j < b → ∀ y,
      (a.law δ (m j - m i) y).expect (fun z =>
        ∑ t ∈ T, mark (s t i y) * f t j z) ≤ C * (weight i j * q j)) :
    (∑ j ∈ range b, q j) / 4 ≤
      ∑ t ∈ T, ∑ j ∈ range b, (a.law δ (m j) x).expect (net a δ η b m (f t) (s t) j) := by
  have sum (i : ℕ) (_hi : i < b) (y : Position) :
      ∑ t ∈ T, (net a δ η b m (f t) (s t) i y) ≥
      (∑ t ∈ T, f t i y) - η*C*(∑ j ∈ Ico (i+1) b, weight i j*q j) := by
    simp only [net,future,mul_sum,sum_sub_distrib]
    apply sub_le_sub_left
    rw [sum_comm]
    refine sum_le_sum (fun j hj => ?_)
    obtain ⟨lo,hu⟩ := mem_Ico.mp hj
    have w := mul_le_mul_of_nonneg_left (joint i j lo hu y) p
    rw [Law.expect_sum,mul_sum,← mul_assoc] at w
    simpa only [Law.expect_mul,next,mul_assoc] using w
  have at_i (i : ℕ) (hi : i < b) :
      q i/2 - η*C*(∑ j ∈ Ico (i+1) b, weight i j*q j) ≤
      ∑ t ∈ T, (a.law δ (m i) x).expect (net a δ η b m (f t) (s t) i) := by
    have w := (a.law δ (m i) x).mono (fun y => sum i hi y)
    rw [Law.expect_sub,Law.expect_const,Law.expect_sum _ T
        (fun y t => net a δ η b m (f t) (s t) i y)] at w
    exact (sub_le_sub (good i hi) le_rfl).trans w
  have h := sum_le_sum (fun i hi => at_i i (mem_range.mp hi))
  rw [sum_sub_distrib,← sum_div,← mul_sum] at h
  rw [sum_comm]
  have c := mul_le_mul ch (fees q pq) (by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j hj
    obtain ⟨l,u⟩ := mem_Ico.mp hj
    have _t : (i:ℝ)+1 ≤ j := by exact_mod_cast l
    exact mul_nonneg ((by positivity : 0 ≤ 1/(2*((j:ℝ)-i)^2)).trans (weight_le l)) (pq j u))
    (by norm_num)
  linarith only [c,h]

end BorderRank.Tracking.Scan
