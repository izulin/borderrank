import BorderRank.TripodStop

/-! Appendix C, pruning the list of possible stopping times.
The bounds here hold down to a single index and do not assume a
global bound on the variation of the candidate costs. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {J M : ℕ} {b : ℝ}

def distance (i j : ℕ) := max (i-j) (j-i)
def weight (b : ℝ) (i j : ℕ) := 1/(b+distance i j)
def logarithm (b : ℝ) (M : ℕ) := log (1+M/b)

theorem harmonic (hb : 1 ≤ b) (M : ℕ) :
    (∑ n ∈ range M, 1/(b+n)) ≤ 2*logarithm b M := by
  have pb : 0 < b := by linarith
  have aux (x : ℝ) (hx : 1 ≤ x) :
      1/x ≤ 2*(log (x+1)-log x) := by
    have p : 0 < x := by linarith
    have u := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [log_div p.ne' (by positivity),
      show x/(x+1) = 1-1/(x+1) by field_simp;ring] at u
    have a : 1/x ≤ 2*(1/(x+1)) := by field_simp;linarith
    linarith
  let f (n : ℕ) := log (b+n)
  calc
    _ ≤ ∑ n ∈ range M, 2*(f (n+1)-f n) := by
      refine sum_le_sum fun n _ => ?_
      simpa [f,← add_assoc] using aux (b+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = 2*logarithm b M := by
      rw [← mul_sum,sum_range_sub,logarithm,show 1+(M:ℝ)/b = (b+M)/b by field_simp,
        log_div (by positivity) pb.ne']
      simp [f]

theorem column (hb : 1 ≤ b) {I : Finset ℕ} (hi : I ⊆ Ico J (J+M)) {j : ℕ} (hj : j ∈ I) :
    (∑ i ∈ I, weight b i j) ≤ 4 * logarithm b M := by
  have bounds := mem_Ico.mp (hi hj)
  have one (S : Finset ℕ) (f : ℕ → ℕ) (le : ∀ i ∈ S, f i < M)
      (eq : ∀ i ∈ S, distance i j = f i) (inj : Set.InjOn f S) :
      (∑ i ∈ S, weight b i j) ≤ 2 * logarithm b M := by
    apply le_trans _ (harmonic hb M)
    have sub : S.image f ⊆ range M := by
      intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (le k hk)
    refine le_trans (b := ∑ i ∈ S.image f, 1/(b+i)) ?_
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_image inj]
    exact le_of_eq (sum_congr rfl (fun i h => by rw [weight,eq i h]))
  rw [← sum_filter_add_sum_filter_not I (fun i => i ≤ j)]
  rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
  apply add_le_add
  · apply one _ (fun i => j-i)
    · intro i h;have := mem_Ico.mp (hi (mem_filter.mp h).1);omega
    · intro i h;have := (mem_filter.mp h).2;unfold distance;omega
    · intro i h k v a;have := (mem_filter.mp h).2;have := (mem_filter.mp v).2;dsimp at a;omega
  · apply one _ (fun i => i-j)
    · intro i h;have := mem_Ico.mp (hi (mem_filter.mp h).1);omega
    · intro i h;have := (mem_filter.mp h).2;unfold distance;omega
    · intro i h k v a;have := (mem_filter.mp h).2;have := (mem_filter.mp v).2;dsimp at a;omega

def near (I : Finset ℕ) (b : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ I, v j * weight b i j

theorem select_half {I : Finset ℕ} (hI : I ⊆ Ico J (J+M))
    (hb : 1 ≤ b) (hM : 1 ≤ M) {v : ℕ → ℝ} (hv : ∀ i ∈ I, 0 ≤ v i) :
    ∃ S ⊆ I, (∑ i ∈ I, v i) ≤ 2*(∑ i ∈ S, v i) ∧
      ∀ i ∈ S, near I b v i ≤ 8*logarithm b M*v i := by
  have p : 0 < logarithm b M := by
    unfold logarithm
    apply log_pos
    linarith [show 0 < (M:ℝ)/b by positivity]
  let ok := fun i => near I b v i ≤ 8*logarithm b M*v i
  refine ⟨I.filter ok,filter_subset _ _,?_,fun i h => (mem_filter.mp h).2⟩
  have e : (∑ i ∈ I, near I b v i) ≤ 4*logarithm b M*∑ i ∈ I, v i := by
    unfold near
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (column hb hI hj) (hv j hj)
  have g : 8*logarithm b M * (∑ i ∈ I.filter (fun i => ¬ok i), v i) ≤
      ∑ i ∈ I, near I b v i := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (g := near I b v) (fun i h =>
      (not_le.mp (mem_filter.mp h).2).le)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
      sum_nonneg fun j h => mul_nonneg (hv j h) (by unfold weight;positivity))
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [g,e,congrArg (fun x => logarithm b M * x) (sum_filter_add_sum_filter_not I ok v)]

end BorderRank.Tripod.Capped
