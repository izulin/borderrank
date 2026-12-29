import BorderRank.TripodDirect
import BorderRank.TripodRounding

/-! Appendix H. Turn independent outputs into a common prescribed
number of products. The product C is returned once with each answer. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Finset
universe u
variable {K : Type u} [Field K] {n R a : ℕ} {C T X W : Tensor K} {h : Arms} {y : ℝ}

theorem join_batch (k m : ℕ) (A : Tensor K) :
    batch k (batch m A) ⊵ batch (k*m) A :=
  (Deg.unassoc _ _ _).trans ((unitTensor.join K k m).right _)

theorem split_batch (k m : ℕ) (A : Tensor K) :
    batch (k*m) A ⊵ batch k (batch m A) :=
  ((unitTensor.split K k m).right _).trans (Deg.assoc _ _ _)

theorem fill_one (b : ℕ) (complete : X.prod W ⊵ T) (C : Tensor K) :
    batch (br (batch b X)) (W.prod C) ⊵ batch b (T.prod C) :=
  ((realizes _).right _).trans ((Deg.assoc _ _ _).trans
    ((((Deg.unassoc _ _ _).trans (complete.right C))).left _))

theorem fill_groups (k m b : ℕ) (complete : X.prod W ⊵ T) (C : Tensor K) :
    batch k (batch m (W.prod C)) ⊵ batch (k*m/br (batch b X)*b) (T.prod C) := by
  let u := br (batch b X)
  have le : k*m/u*u ≤ k*m := Nat.div_mul_le_self _ _
  exact (join_batch _ _ _).trans (((unitTensor.mono K le).right _).trans
    ((split_batch _ _ _).trans (((fill_one b complete C).left _).trans (join_batch _ _ _))))

theorem collect_raw (X W : Fin n → Tensor K) (b m : Fin n → ℕ)
    (supply : batch a C ⊵ direct (fun i => batch (m i) ((W i).prod C)))
    (complete : ∀ i,(X i).prod (W i) ⊵ T) (k : ℕ)
    (count : R ≤ ∑ i,(k*m i/br (batch (b i) (X i)))*b i) :
    Conv (k*a) C R (T.prod C) := by
  refine (split_batch k a C).trans ((supply.left _).trans (Deg.trans ?_
    ((unitTensor.mono K count).right _)))
  exact direct_batch _ _ _ _ fun i => fill_groups k (m i) (b i) (complete i) C

theorem collect_zero (s : Contact K h) (C T : Tensor K) (R : ℕ) (hy : y ≤ 0) :
    ∃ r : ℕ, Conv r C R (T.prod C) ∧ y/6 ≤ R*s.f T/r := by
  refine ⟨br (batch R T),((realizes _).right C).trans (Deg.assoc _ _ _),?_⟩
  exact (div_nonpos_of_nonpos_of_nonneg hy (by norm_num : (0:ℝ) ≤ 6)).trans
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (s.nonneg _)) (Nat.cast_nonneg _))

theorem collect (s : Contact K h) (X W : Fin n → Tensor K) (b m : Fin n → ℕ)
    (pa : 0 < a) (pR : 0 < R) (hy : y ≤ 1) (bound : ∑ i,b i ≤ R)
    (rpos : ∀ i,0 < br (batch (b i) (X i)))
    (supply : batch a C ⊵ direct (fun i => batch (m i) ((W i).prod C)))
    (complete : ∀ i,(X i).prod (W i) ⊵ T)
    (cost : (a:ℝ) ≤ 2*s.f T)
    (yield : y ≤ ∑ i,(m i:ℝ)*b i / br (batch (b i) (X i))) :
    ∃ r : ℕ, Conv r C R (T.prod C) ∧ y/6 ≤ R*s.f T/r := by
  by_cases py : 0 < y
  · obtain ⟨k,pk,fee,count⟩ := rounded_groups py hy pR rpos bound yield
    refine ⟨k*a,collect_raw X W b m supply complete k count,?_⟩
    rw [Nat.cast_mul,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg R)]
  exact collect_zero s C T R (le_of_not_gt py)

end BorderRank.Tripod.Sharing
