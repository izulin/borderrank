import BorderRank.Tripod

/-! Explicit arms and curvature for the shape (1,1,γ). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real
variable {γ β M : ℝ}

/-- Contact point of a two-equal-sided product. -/
def widthArms (g : 1/2 < γ) : Arms where
  X := (2*γ+1)/(8*γ^2)
  Y := (4*γ^2-1)/(8*γ^2)
  Z := (4*γ^2-1)/(8*γ^2)
  Xpos := by have : 0 < γ := by linarith
             positivity
  Ypos := div_pos (by nlinarith) (by positivity)
  Zpos := div_pos (by nlinarith) (by positivity)
  unit := by
    have a : 0 < γ := by linarith
    have e : 1/((2*γ+1)/(8*γ^2)) + 1/((4*γ^2-1)/(8*γ^2)) +
        1/((4*γ^2-1)/(8*γ^2)) = 8*γ^2/(2*γ-1) := by
      have c : 0 < 2*γ-1 := by linarith
      rw [show 4*γ^2-1=(2*γ-1)*(2*γ+1) by ring]
      field_simp
      ring
    unfold G harmonic
    rw [e]
    field_simp
    ring

theorem width_rates (g : 1/2 < γ) :
    let h := widthArms g
    2*h.X+h.Y+h.Z = 1+1/(2*γ) ∧ h.Y+h.Z = 1-1/(4*γ^2) ∧ h.Y = h.Z := by
  have p : 0 < γ := by linarith
  dsimp only [widthArms]
  exact ⟨by field_simp; ring,by field_simp; ring,rfl⟩

/-- The derivative with respect to log width has a uniform gap from 1
on each interval. The adjacent arms are bounded below there as well. -/
theorem width_slack (g : 1/2 < γ) (m : 2 ≤ M)
    (both : γ ∈ Set.Icc (1/2+1/M) M) :
    let h := widthArms g
    1/(8*M^5) ≤ (1-(h.Y+h.Z))*h.Y := by
  have a : 0 < γ := by linarith
  have b : 0 < M := by linarith
  have c : 0 < 4*γ^2-1 := by nlinarith
  have le : 4/M ≤ 4*γ^2-1 := by
    rw [show 4/M = 4*(1/M) by ring]
    linarith [both.1,sq_nonneg (γ-1/2)]
  dsimp only
  rw [(width_rates g).2.1,sub_sub_cancel]
  change _ ≤ 1/(4*γ^2)*((4*γ^2-1)/(8*γ^2))
  calc
    _ = 1/(4*M^2)*((4/M)/(8*M^2)) := by field_simp
    _ ≤ _ := by gcongr <;> exact both.2

theorem tangent (g : 1/2 < γ) (hb : 1/2 ≤ β) :
    (1+2*β)^2/(4*β) ≤ 1+1/(2*γ) + (1-1/(4*γ^2))*β + 2*(β-γ)^2 := by
  have a : 0 < γ := by linarith
  have b : 0 < β := by linarith
  calc
    _ = 1+1/(2*γ) + (1-1/(4*γ^2))*β + (1/(4*β*γ^2))*(β-γ)^2 := by
      field_simp
      ring
    _ ≤ _ := by
      have c : 1/(4*β*γ^2) ≤ 2 := by
        calc
          _ ≤ (1:ℝ)/(4*(1/2)*(1/2)^2) := by gcongr
          _ = _ := by norm_num
      gcongr

theorem rounded_log {x : ℝ} (hx : 1 < x) (h : 0 ≤ β) :
    β * log x ≤ log (⌈x^β⌉₊:ℝ) ∧ log (⌈x^β⌉₊:ℝ) ≤ β * log x + 1 := by
  have p : 0 < x := by linarith
  have v := Real.one_le_rpow hx.le h
  have w := Nat.le_ceil (x^β)
  rw [← Real.log_rpow p]
  refine ⟨log_le_log (by positivity) w,?_⟩
  calc
    _ ≤ log (x^β*2) := log_le_log (by linarith) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ x^β by positivity)])
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem close_sq {x : ℝ} (hx : 0 < x) (h : |β-γ| ≤ 1/√x) :
    (β-γ)^2 * x ≤ 1 := by
  apply (le_div_iff₀ hx).mp
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [div_pow,sq_sqrt hx.le,one_pow]

end BorderRank.Tripod.Sharing
