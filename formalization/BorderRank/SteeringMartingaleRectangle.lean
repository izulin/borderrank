import BorderRank.SteeringMartingaleShape
import BorderRank.TripodShape

/-! # Mapping the curved branch of the exponent to target proportions -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape

variable {x y z M : ℝ}

/-- The common lower mass depends only on the aspect ratio bound,
including directions exactly on the transition surface. -/
theorem rectangle_bounded (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y)
    (strict : x*y ≤ z*(x+y)) (hm : 1 ≤ M) (h₁ : x ≤ M*z) (h₂ : y ≤ M*z) :
    ∃ g : Direction, g.c = 1/(9*M) ∧
      side g.z 1 = x/Tripod.curve x y z ∧ side g.z 2 = y/Tripod.curve x y z ∧
      side g.z 0 = z/Tripod.curve x y z := by
  have hX := hz.trans_le hx
  have hY := hz.trans_le hy
  have hM := zero_lt_one.trans_le hm
  let S := x*y+x*z+y*z
  have hS : 0 < S := by unfold S;positivity
  let u : Triple := fun i => if i=0 then x*y/S else if i=1 then y*z/S else x*z/S
  have pairs : y*z ≤ x*y ∧ x*z ≤ x*y := ⟨by nlinarith, by nlinarith⟩
  have hsum : ∑ i, u i = 1 := by
    rw [Fin.sum_univ_three]
    change x*y/S+y*z/S+x*z/S = 1
    field_simp
    unfold S
    ring
  have hxy : S ≤ 3*x*y := by unfold S; linarith
  have hu (i : Fin 3) : u i ≤ 1/2 := by
    have h₀ : x*y/S ≤ 1/2 := by rw [div_le_iff₀ hS];unfold S;linarith
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases h with rfl|rfl|rfl
    · exact h₀
    · exact (div_le_div_of_nonneg_right pairs.1 hS.le).trans h₀
    · exact (div_le_div_of_nonneg_right pairs.2 hS.le).trans h₀
  have hl (i : Fin 3) : 3*(1/(9*M)) ≤ u i := by
    have h₀ : 3*(1/(9*M)) ≤ y*z/S := by
      field_simp
      linarith only [hxy,mul_le_mul_of_nonneg_right h₁ hY.le]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases h with rfl|rfl|rfl
    · exact h₀.trans (div_le_div_of_nonneg_right pairs.1 hS.le)
    · exact h₀
    · change 3*(1/(9*M)) ≤ x*z/S
      field_simp
      linarith only [hxy,mul_le_mul_of_nonneg_right h₂ hX.le]
  let g : Direction := ⟨u,1/(9*M),by positivity,hl,hu,hsum⟩
  refine ⟨g,rfl,?_,?_,?_⟩
  · change 4*(x*z/S)*(x*y/S) = x/(S^2/(4*x*y*z))
    field_simp
  · change 4*(x*y/S)*(y*z/S) = y/(S^2/(4*x*y*z))
    field_simp
  · change 4*(y*z/S)*(x*z/S) = z/(S^2/(4*x*y*z))
    field_simp

theorem rectangle (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y)
    (strict : x*y ≤ z*(x+y)) :
    ∃ g : Direction, side g.z 1 = x/Tripod.curve x y z ∧
      side g.z 2 = y/Tripod.curve x y z ∧ side g.z 0 = z/Tripod.curve x y z := by
  let m := max x y/z
  have hm : 1 ≤ m := (one_le_div hz).mpr (hx.trans (le_max_left _ _))
  have he : m*z = max x y := div_mul_cancel₀ _ hz.ne'
  obtain ⟨g,_,h⟩ := rectangle_bounded hz hx hy strict hm
    (by rw [he];exact le_max_left _ _) (by rw [he];exact le_max_right _ _)
  exact ⟨g,h⟩

end BorderRank.Steering.GoodPath.Shape
