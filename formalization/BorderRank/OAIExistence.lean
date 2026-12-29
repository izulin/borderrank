import OAI.LinearAlgebra.MatrixExponent.FieldFormula

/-!
# One compatible price system for all points on the tripod

We extract the homogeneous atlas itself from the argument proving
the exponent in OAI's MatrixExponent library. The proof below adapts
the face argument of Rectangle/Face/Contact.lean and the synchronization
alternative of Valued/Shared.lean (OpenAI, Apache 2.0), keeping the same
atlas in the conclusion. No assumption about a spectral witness is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent
open MatrixExponent.Rectangle MatrixExponent.Rectangle.Minimum MatrixExponent.Rectangle.Face
open Filter Set
open scoped Topology
namespace BorderRank.OAI

theorem exact_label {F : Type} [Field F] [Infinite F] {A : MatrixExponent.Prices.Atlas F Twig}
    (hA : Twig.Homogeneous A) (zero : limit (Twig.label A) 1 1 = 0)
    (v : Vec) (hv : Positive v) :
    Twig.label A v = dStar (v 0) (v 1) (v 2) := by
  let D := Twig.label A
  have h : StarTripod F D := hA.star
  have u : Uniform (defect D) := hA.uniform
  have base (y : ℝ) (hy : 0 < y) :
      Tendsto (fun r => defect D ![r, y, 1]) (𝓝[>] 0) (𝓝 0) := by
    have half : (0 : ℝ) < 1/2 := by norm_num
    have z : lifted D ![1,1/2,1/2] = 0 := by
      norm_num [lifted,Matrix.cons_val_two,D,zero]
    have q := vanishes (regular h) (comparison h u) (positive zero_lt_one half half) z
      (positive hy half half)
    norm_num [lifted, Matrix.cons_val_two] at q
    have lim := tends h hy zero_lt_one
    rwa [q] at lim
  have first (r t : ℝ) : ray (defect D) ![r,1,1] 0 t = defect D ![r+t,1,1] := by
    unfold ray
    congr 1
    ext i
    fin_cases i <;> simp [move]
  have second (r t : ℝ) : ray (defect D) ![r,1,1] 1 t = defect D ![r,1+t,1] := by
    unfold ray
    congr 1
    ext i
    fin_cases i <;> simp [move]
  obtain ⟨E,_,cmp⟩ := u _ (positive zero_lt_one zero_lt_one zero_lt_one)
  suffices ∃ w, Positive w ∧ defect D w = 0 by
    obtain ⟨w,hw,e⟩ := this
    have q := vanishes h.toTripod.regular u.interior hw e
      (show Positive v⁻¹ from fun i => inv_pos.mpr (hv i))
    rwa [defect_inv D hv, sub_eq_zero] at q
  apply Minimum.face_zero h.toTripod.regular (E := E) (by norm_num : (0 : ℝ) ≤ 2) base
  · intro r hr t ht
    have q := (h.step (positive hr.1 zero_lt_one zero_lt_one) 0 le_rfl ht).1
    rw [ray_zero, first, Fin.sum_univ_three] at q
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,sub_zero] at q
    have b : t/(r+1+1)^2 ≤ t := div_le_self ht (by nlinarith [hr.1])
    linarith
  · intro r hr t ht
    have q := (h.step (positive hr.1 zero_lt_one zero_lt_one) 1 le_rfl ht).2
    rw [ray_zero, second] at q
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, one_pow, div_one] at q
    linarith
  · intro r hr t ht
    rw [← second]
    exact h.tail (positive hr.1 zero_lt_one zero_lt_one) 1 ht
  · intro r hr
    refine cmp _ (positive hr.1 zero_lt_one zero_lt_one) ?_ le_rfl le_rfl 0 1
    intro i
    fin_cases i <;> simp
    linarith [hr.2]

theorem existence {F : Type} [Field F] [Infinite F] [Countable F]
    (no : ¬ MatrixExponent.Prices.SharedPrice F) :
    ∃ A : MatrixExponent.Prices.Atlas F Twig, Twig.Homogeneous A ∧
      ∀ v : Vec, Positive v → Twig.label A v = dStar (v 0) (v 1) (v 2) := by
  by_contra miss
  apply no
  obtain ⟨E,_,_,_,inc⟩ := Valued.uncountable_extension F
  refine Valued.sharedPrice_of_disk inc fun S _ _ _ f hf hs =>
    Valued.diskSync_of_collapse inc f hf hs fun _ _ H => H.gap_eq_zero ?_
  intro Y _ M
  obtain ⟨A,hA,hz⟩ := M.tripod
  exact miss ⟨A,hA,exact_label hA hz⟩

theorem positive (F : Type) [Field F] [Finite F] :
    ∃ A : MatrixExponent.Prices.Atlas (AlgebraicClosure F) Twig, Twig.Homogeneous A ∧
      ∀ v : Vec, Positive v → Twig.label A v = dStar (v 0) (v 1) (v 2) := by
  have : Countable (AlgebraicClosure F) := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  apply existence
  intro h
  exact incompatible (seed _) (BatchDescent.manyList F) (compresses_of_shared_price h).lists

end BorderRank.OAI
