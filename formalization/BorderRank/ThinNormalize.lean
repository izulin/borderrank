import BorderRank.SteeringShapeTensor

/-! Translate the normalized threshold estimate of the thin-matrix
paper to three arbitrary logarithmic sides. The enlarged base also
absorbs the bounded-size case in the uniform constant. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border
universe u

variable {x y z c T : ℝ}

theorem power_side (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T) :
    ⌈exp x⌉₊ ≤ ⌈exp ((x+y)/2+T) ^ (2*x/(x+y))⌉₊ := by
  apply Nat.ceil_mono
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp]
  apply exp_monotone
  field_simp
  linarith [mul_nonneg hT hx.le]

theorem threshold_side (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T)
    (hz : z ≤ x*y/(x+y)) :
    ⌈exp z⌉₊ ≤ ⌈exp ((x+y)/2+T) ^ ((2*x/(x+y))*(2*y/(x+y))/2)⌉₊ := by
  apply Nat.ceil_mono
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp]
  apply exp_monotone
  apply hz.trans
  field_simp
  linarith [mul_nonneg (mul_nonneg hT hx.le) hy.le]

theorem normalize (hc : 0 < c) (h₁ : c ≤ 1) (hT : 0 ≤ T)
    (bound : ∀ p q : ℝ, c^2 ≤ p → p ≤ 2-c^2 → p+q=2 →
      ∀ N : ℝ, T ≤ N → ∀ (F : Type u) [Field F],
        ∃ r : ℕ, Ranked r (matrix F ⌈N^p⌉₊ ⌈N^q⌉₊ ⌈N^(p*q/2)⌉₊) ∧ (r:ℝ) ≤ 3*N^2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c := by
  refine ⟨3*exp (2*T),by linarith [add_one_le_exp (2*T)],?_⟩
  intro F _ _ x y z hx hy _ lo hi hz
  have hsq : c^2 ≤ 1 := by nlinarith
  have l : c^2 ≤ 2*x/(x+y) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hsq hx.le]
  have u : 2*x/(x+y) ≤ 2-c^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hsq hy.le]
  have t : 2*x/(x+y)+2*y/(x+y)=2 := by field_simp
  have e : T ≤ exp ((x+y)/2+T) := by linarith [add_one_le_exp ((x+y)/2+T)]
  obtain ⟨r,rank,cap⟩ := bound _ _ l u t _ e F
  have q := power_side hy hx hT
  rw [add_comm y x] at q
  refine ⟨r,cap.trans ?_,rank.transfer
    (shrink F (power_side hx hy hT) q (threshold_side hx hy hT hz))⟩
  rw [mul_assoc,← exp_add,← exp_nat_mul]
  exact le_of_eq (by push_cast;ring_nf)

open Filter Topology

theorem uniform_error (hc : 0 < c) (h₁ : c ≤ 1) {error : ℝ → ℝ}
    (he : Tendsto error atTop (𝓝 0))
    (bound : ∀ p q : ℝ, c^2 ≤ p → p ≤ 2-c^2 → p+q=2 →
      ∀ N : ℝ, 2 ≤ N → ∀ (F : Type u) [Field F],
        ∃ r : ℕ, Ranked r (matrix F ⌈N^p⌉₊ ⌈N^q⌉₊ ⌈N^(p*q/2)⌉₊) ∧
          (r:ℝ) ≤ (2+error N)*N^2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  apply normalize hc h₁ (show 0 ≤ max T 2 by exact le_max_of_le_right (by norm_num))
  intro p q hp hq h N hN F _
  obtain ⟨l,u⟩ := max_le_iff.mp hN
  obtain ⟨r,m,hr⟩ := bound p q hp hq h N u F
  have e : error N < 1 := hT N l
  exact ⟨r,m,hr.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N))⟩

end BorderRank.Steering.Frame.Shape
