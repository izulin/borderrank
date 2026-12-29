import BorderRank.TrackingRewards

/-! A sufficient criterion for the value averaged over the initial
width. A test needs a large interval of useful translations with
positive probability. No local limit theorem is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Scan
open Real Steering Finset
open scoped Classical
variable {r n b : ℕ} {δ η C : ℝ} {v : Triple}

def portionOf (p q : ℝ) := if q ≤ p then 1 else p/q

theorem portionOf_mem {p q : ℝ} (h : 0 ≤ p) : portionOf p q ∈ Set.Icc (0:ℝ) 1 := by
  unfold portionOf
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next nh =>
    have hp := h.trans_lt (lt_of_not_ge nh)
    exact ⟨div_nonneg h hp.le,(div_le_one hp).mpr (le_of_not_ge nh)⟩

theorem portionOf_mul {p q : ℝ} (h : 0 ≤ p) : portionOf p q*q = min p q := by
  unfold portionOf
  split
  · next l => rw [one_mul,min_eq_right l]
  next nh =>
    have hp := h.trans_lt (lt_of_not_ge nh)
    exact (div_mul_cancel₀ _ hp.ne').trans (min_eq_left (le_of_not_ge nh)).symm

theorem overlap
    {T : Finset ℤ} (μ : Law Position) {f : ℤ → Position → ℝ} {q c : ℝ}
    (pq : 0 ≤ q) (pf : ∀ t ∈ T, ∀ y, 0 ≤ f t y)
    (cap : ∀ y, ∑ t ∈ T, f t y ≤ q)
    (s : ℤ → Prop) (hit : μ.expect (fun y => mark (∃ t ∈ T, s t ∧ 0 < f t y)) ≤ c) :
    μ.expect (fun y => ∑ t ∈ T, mark (s t) * f t y) ≤ c*q := by
  rw [mul_comm c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hit pq)
  rw [← Law.expect_mul]
  apply μ.mono
  intro y
  by_cases e : ∃ t ∈ T, s t ∧ 0 < f t y
  · rw [mark,ite_eq_left e,mul_one]
    exact (sum_le_sum (fun t ht => mul_le_of_le_one_left (pf t ht y) (mark_hi _))).trans (cap y)
  rw [show mark (∃ t ∈ T, s t ∧ 0 < f t y) = 0 by simp [mark,e],mul_zero]
  apply sum_nonpos
  intro t ht
  by_cases h : s t
  · have w : f t y ≤ 0 := le_of_not_gt (fun he => e ⟨t,ht,h,he⟩)
    simpa [mark,h] using w
  simp [mark,h]

theorem hits (T : Finset ℤ) {A : Arena} (a : Pattern v A.r)
    (p : 0 ≤ η) (pp : η ≤ 1) (ch : η*C ≤ 1/4)
    (m : ℕ → ℕ) (mono : ∀ i j, i ≤ j → j ≤ b → m i ≤ m j)
    (time : n+m b ≤ A.L)
    (s : ℤ → ℕ → Position → Prop)
    (q : ℕ → ℝ) (pq : ∀ i < b, 0 ≤ q i)
    {g : ℤ → Pay} (pg : ∀ t, ∀ i y, g t i y ∈ Set.Icc (0:ℝ) 1)
    (d : ℕ) (x : Position)
    (good : ∀ i < b,
      (a.law A.δ (m i) x).expect (fun y =>
        mark (¬ q i ≤ ∑ t ∈ T, mark (s t i y)*A.value (g t) d (n+m i) y)) ≤ 1/2)
    (joint : ∀ i j, i < j → j < b → ∀ y,
      (a.law A.δ (m j - m i) y).expect (fun z =>
        mark (∃ t ∈ T, s t i y ∧ s t j z)) ≤ C * weight i j) :
    η * ((∑ j ∈ range b, q j) / 4) ≤ ∑ t ∈ T, A.value (g t) (d+1) n x := by
  let R (t : ℤ) (i : ℕ) (y : Position) := mark (s t i y) * A.value (g t) d (n+m i) y
  let total (i : ℕ) (y : Position) := ∑ t ∈ T, R t i y
  let f : ℤ → Pay := fun t i y => portionOf (q i) (total i y) * R t i y
  have pR (t : ℤ) (i : ℕ) (y : Position) : 0 ≤ R t i y :=
    mul_nonneg (mark_pos _) (A.bounded d _ y (pg t)).1
  have ps (i : ℕ) (y : Position) : 0 ≤ total i y := sum_nonneg (fun t _ => pR t i y)
  have pf (t : ℤ) (i : ℕ) (h : i < b) (y : Position) : 0 ≤ f t i y :=
    mul_nonneg (portionOf_mem (pq i h)).1 (pR _ _ _)
  have fee (t : ℤ) (i : ℕ) (h : i < b) (y : Position) :
      f t i y ≤ A.value (g t) d (n+m i) y :=
    (mul_le_of_le_one_left (pR _ _ _) (portionOf_mem (pq i h)).2).trans
      (mul_le_of_le_one_left (A.bounded d _ _ (pg t)).1 (mark_hi _))
  have off (t : ℤ) (i : ℕ) (_ : i < b) (y : Position) (no : ¬ s t i y) : f t i y = 0 := by
    simp [f,R,mark,no]
  have eq (i : ℕ) (hi : i < b) (y : Position) :
      (∑ t ∈ T, f t i y) = min (q i) (total i y) := by
    unfold f
    rw [← mul_sum]
    exact portionOf_mul (pq i hi)
  have cover (i : ℕ) (hi : i < b) :
      q i/2 ≤ (a.law A.δ (m i) x).expect (fun y => ∑ t ∈ T, f t i y) := by
    let μ := a.law A.δ (m i) x
    have hg : μ.expect (fun y => mark (¬ q i ≤ total i y)) ≤ 1/2 := good i hi
    have h := μ.mono (f := fun y => q i - q i * mark (¬ q i ≤ total i y))
      (g := fun y => ∑ t ∈ T, f t i y) (fun y => by
        rw [eq i hi]
        by_cases e : q i ≤ total i y
        · simp [mark,e]
        simp [mark,e,pq i hi,ps i y])
    rw [Law.expect_sub,Law.expect_const,Law.expect_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_left hg (pq i hi)]
  have bad (i j : ℕ) (h : i < j) (hj : j < b) (y : Position) :
      (a.law A.δ (m j-m i) y).expect (fun z =>
        ∑ t ∈ T, mark (s t i y)*f t j z) ≤ C*(weight i j*q j) := by
    rw [← mul_assoc]
    apply overlap _ (pq j hj) (fun t _ => pf t j hj)
      (fun z => (eq j hj z).le.trans (min_le_left _ _))
    apply le_trans _ (joint i j h hj y)
    apply Law.mono
    intro z
    by_cases e : ∃ t ∈ T, s t i y ∧ 0 < f t j z
    · obtain ⟨t,ht,si,sj⟩ := e
      have e' : ∃ t ∈ T, s t i y ∧ s t j z := ⟨t,ht,si,
        by_contra fun no => sj.ne' (off t j hj z no)⟩
      exact (mark_hi _).trans_eq (by simp [mark,e'])
    exact (by simp [mark,e] : mark (∃ t ∈ T, s t i y ∧ 0 < f t j z) ≤ 0).trans (mark_pos _)
  apply le_trans (mul_le_mul_of_nonneg_left (aggregate T a m q pq p ch f s x cover bad) p)
  rw [mul_sum]
  exact sum_le_sum (fun t _ => starting a p pp rfl m mono time (f t) (s t) (pf t) (off t)
    (pg t) d (fee t) x)

end BorderRank.Tracking.Scan
