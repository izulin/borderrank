import BorderRank.SteeringHarvest

/-!
Initial and terminal scalar budgets. Both are polynomial degenerations
valid over every field. For the terminal conversion we replace ordinary
evaluation by selecting the diagonal of the convolution with weights.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border

universe u
variable {H K m n t : ℕ}

/-- Two univariate multiplications, indexed by excess and by x exponent. -/
theorem aux_rank (F : Type u) [Field F] (K : ℕ) (h : 0 < H) :
    Ranked (2*H*(K+2*H)) (aux F H K) := by
  have h₁ := (convolution_rank F H H).mono (show H+H-1 ≤ 2*H by omega)
  have h₂ := (convolution_rank F H (K+H)).mono (show H+(K+H)-1 ≤ K+2*H by omega)
  apply (h₁.prod h₂).transfer
  refine Deg.select (fun x => (⟨excess x,excess_lt x⟩,
      ⟨xpos x,by have := xpos_le x; have := excess_lt x; omega⟩))
    (fun x => (⟨excess x,excess_lt x⟩,
      ⟨xpos x,by have := xpos_le x; have := excess_lt x; omega⟩))
    (fun x => (⟨excess x,by have := excess_lt x; omega⟩,
      ⟨xpos x,by have := xpos_le x; have := excess_lt x; omega⟩)) ?_
  intro x y z
  dsimp only [Tensor.prod,convolution,aux]
  split_ifs <;> simp <;> tauto

/-- Multiplying polynomials of lengths m,n supplies min(m,n) independent
scalars. The weight on a supported triple differs from 4t² by (i-j)². -/
theorem scalar_supply (F : Type u) [Field F] (hm : t ≤ m) (hn : t ≤ n) :
    Deg (convolution F m n) (diag F t) := by
  refine weight_select (Fin.castLE hm) (Fin.castLE hn)
    (fun z => ⟨2*z.val,by omega⟩)
    (fun i => 2*i.val^2) (fun j => 2*j.val^2) (fun z => 4*t^2-4*z.val^2) (4*t^2) ?_
  intro x y z
  change Fin t at x y z
  have hu := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left z.isLt.le 2)
  have he := Nat.add_sub_of_le hu
  dsimp only [convolution,diag,Fin.val_castLE]
  by_cases h : x=y ∧ y=z
  · obtain ⟨rfl,rfl⟩ := h
    left
    refine ⟨by omega,?_⟩
    simp [two_mul]
  · right
    rw [ite_eq_right h]
    refine ⟨rfl,?_⟩
    by_cases hsum : x.val+y.val=2*z.val
    · right
      have hne : x.val ≠ y.val := by
        intro hd
        exact h ⟨Fin.ext hd,Fin.ext (by omega)⟩
      have hsq := congrArg (· ^ 2) hsum
      rcases lt_or_gt_of_ne hne with hxy | hxy
      · nlinarith only [he,hsq,Nat.mul_le_mul (show x.val+1 ≤ y.val by omega)
          (show x.val+1 ≤ y.val by omega),Nat.mul_le_mul_right x.val hxy.le,
          Nat.mul_le_mul_left (y.val-x.val) (show x.val+1 ≤ y.val by omega),
          Nat.mul_sub_left_distrib y.val y.val x.val,
          Nat.mul_sub_left_distrib x.val y.val x.val]
      · nlinarith only [he,hsq,Nat.mul_le_mul (show y.val+1 ≤ x.val by omega)
          (show y.val+1 ≤ x.val by omega),Nat.mul_le_mul_right y.val hxy.le]
    · left; simp [hsum]

end BorderRank.Steering
