import BorderRank.TripodRectNormal

/-! The reverse moment inequality and the exact normalized maximum at each size. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w : ℝ} {J M j r : ℕ}

theorem harmonic_ray {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ray b 1 M ≤ (1+b)*∑ j ∈ Icc 1 M, 1/(1+b*j) := by
  unfold ray
  simp only [one_pow,div_one]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M+1),Nat.cast_succ]
    let A := 1+b*M
    have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
    have hp : 0 < A := by linarith
    have he : 1+b*(M+1:ℝ) = A+b := by unfold A;ring
    have h₁ := log_le_sub_one_of_pos (show 0 < (A+b)/A by positivity)
    rw [log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at h₁
    have h₂ : 1/b * log (A+b) ≤ 1/b * log A + 1/A := by
      field_simp
      have h₃ : log (A+b)-log A ≤ b/A := by linarith
      rw [le_div_iff₀ hp] at h₃
      linarith
    have h₃ : 1/A ≤ (1+b)*(1/(A+b)) := by
      field_simp
      nlinarith
    rw [he,mul_add (1+b)]
    exact h₂.trans (add_le_add ih h₃)

def scaleFactor (a b c : ℝ) (j : ℕ) := exp (rounded a b c j-speed a b c*j)^2

theorem change_units (K : Type u) [Field K] (a b c : ℝ) (j r : ℕ) :
    reciprocal (surplus a b c) 1 (normalized K a b c) j r =
      scaleFactor a b c j * reciprocal (surplus a b c) 1 (H K a b c) j r := by
  unfold reciprocal normalized scaleFactor H
  rw [exp_sub]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,mul_pow,inv_pow]
  have ht : (exp (speed a b c*j)^2)⁻¹ * exp (speed a b c*j)^2 = 1 :=
    inv_mul_cancel₀ (by positivity)
  calc
    _ = _ * ((exp (speed a b c*j)^2)⁻¹ * exp (speed a b c*j)^2) := by rw [ht,mul_one]
    _ = _ := by ring

def Peak (b : ℝ) (h : ℕ → ℕ → ℝ) (E : ℕ → ℝ) :=
  ∀ j : ℕ, 1 ≤ j → IsGreatest {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal b 1 h j r} (E j)

theorem Peak.exact {E : ℕ → ℝ} (p : Peak (surplus a b c) (H K a b c) E) :
    Peak (surplus a b c) (normalized K a b c) (fun j => scaleFactor a b c j*E j) := by
  intro j hj
  obtain ⟨r,hr,e⟩ := (p j hj).1
  refine ⟨⟨r,hr,by dsimp;rw [change_units,e]⟩,?_⟩
  rintro x ⟨m,hm,rfl⟩
  rw [change_units]
  exact mul_le_mul_of_nonneg_left ((p j hj).2 ⟨m,hm,rfl⟩) (sq_nonneg _)

theorem Peak.lower {b : ℝ} {h : ℕ → ℕ → ℝ} {E : ℕ → ℝ} (p : Peak b h E) (hj : 1 ≤ j) :
    1 / h j 1 ^ 2 ≤ E j := by
  have u : reciprocal b 1 h j 1 ≤ E j := (p j hj).2 ⟨1,le_rfl,rfl⟩
  simpa [reciprocal,Density.excess] using u

theorem Peak.reverse {b : ℝ} {h : ℕ → ℕ → ℝ} {E : ℕ → ℝ} (p : Peak b h E)
    (hb : 0 < b) (upper : ∀ j, 1 ≤ j → h j 1 ≤ D*√(1+b*j))
    (pos : ∀ j, 1 ≤ j → 0 < h j 1) (M : ℕ) :
    ray b 1 M ≤ (1+b)*D^2 * ∑ j ∈ Icc 1 M, E j := by
  apply (harmonic_ray hb M).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h₁ := (mem_Icc.mp hj).1
  have h₂ := pos j h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.lower h₁) (sq_nonneg D))
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he := pow_le_pow_left₀ h₂.le (upper j h₁) 2
  rw [mul_pow,sq_sqrt (by positivity)] at he
  exact he

end BorderRank.Tripod.Capped.Rect
