import BorderRank.ExceptionalSource
import BorderRank.ExceptionalFar
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
namespace Roster
variable (r : Roster k) {i l : ℕ} {x y : Pt}
def test (i : ℕ) (x : Pt) := ∃ l ∈ (r.board i).S,
  (r.board i).τ l ≤ smooth k+span k ∧ rad (r.m l) x ≤ poly k^2 * (r.board i).τ l

theorem loss (hl : l ∈ (r.board i).S \ (r.board (i+1)).S)
    (no : ¬r.test i x) (step : ‖y-x‖ ≤ poly k*span k) :
    r.kernel (i+1) l y ≤ tiny k := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hl
  have t := (r.active i).time _ a
  have d : (r.board i).τ l ≤ smooth k+span k := by
    have u := (r.alive.mp a).1
    have q : ¬ smooth k ≤ r.T l - tick k (i+1) := fun h => b (r.alive.mpr ⟨u,h⟩)
    rw [tick_succ] at q
    change r.T l - tick k i ≤ _
    linarith
  have c : ¬Close k (smooth k+(r.board i).τ l) (r.m l) x := by
    intro h
    apply no
    refine ⟨l,a,d,?_⟩
    unfold Close at h
    unfold rad
    linarith only [h,mul_le_mul_of_nonneg_left t (sq_nonneg (poly k))]
  have u := (smooth_one k).trans t
  have e := Line.far r.toLarge (le_add_of_nonneg_right (by linarith : 0 ≤ (r.board i).τ l)) step c
  rw [kernel,r.shift_one,← add_sub_assoc]
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg norming)).trans
  rw [mul_left_comm]
  apply (mul_le_of_le_one_right (exp_pos _).le
    (Gaussian_le (by linarith [smooth_one k]) _ _)).trans
  rw [tiny,exp_le_exp];linarith [poly_pos k]

theorem afterMiss (no : ¬r.test i x) (step : ‖y-x‖ ≤ poly k*span k) :
    (r.board i).raw (smooth k-span k) y-r.total (i+1) y ≤ dust k := by
  let S := (r.board i).S \ (r.board (i+1)).S
  have l : (S.card:ℝ) ≤ M k^6 :=
    le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) (r.active i).size
  have p : (r.board i).raw (smooth k-span k) y =
      floor k + ∑ l ∈ (r.board i).S, r.kernel (i+1) l y := by
    refine congrArg (floor k + ·) (sum_congr rfl fun l _ => ?_)
    rw [kernel,r.shift_one,show smooth k+((r.board i).τ l-span k) =
      smooth k-span k+(r.board i).τ l by ring]
    rfl
  rw [p,r.total_eq,add_sub_add_left_eq_sub,← sum_sdiff_eq_sub (r.nested (Nat.le_succ _))]
  apply (sum_le_sum fun _ hl => r.loss hl no step).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right l (show 0 ≤ tiny _ from (exp_pos _).le)).trans (tiny_small _)

theorem missed {a : ℝ} (h : Weight a) (hi : i < rounds k)
    (no : ¬r.test i x) (step : ‖y-x‖ ≤ poly k*span k) :
    r.weight a (i+1) y ≤
      r.reserve a (i+1) y / (r.board i).raw (smooth k-span k) y + span k/M k := by
  let D := (r.board i).raw (smooth k-span k) y
  have p : floor k ≤ D := (r.board i).floor (smudge r.toLarge).le y
  have d := (floor_pos _).trans_le p
  have e : poly k^3*dust k ≤ span k/M k*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (M_pos _),mul_right_comm]
    have g := mul_le_mul (r.toLarge.main_ge (by decide : 3 ≤ 8000)) (le_refl (M k))
      (M_pos k).le (M_pos k).le
    refine (mul_le_mul_of_nonneg_right g (dust_pos _).le).trans
      (le_trans ?_ (p.trans (le_mul_of_one_le_left d.le (span_one _))))
    rw [← sq]
    apply (mul_le_mul_of_nonneg_right (exp_scale k _) (dust_pos _).le).trans
    rw [dust,← exp_add,floor,exp_le_exp,Nat.cast_ofNat]
    linarith [poly_pos k]
  have u : r.weight a (i+1) y ≤ poly k^3 :=
    (div_le_iff₀ (r.total_pos _ _)).mpr (r.reserve_hi h hi y)
  have w := (mul_le_mul_of_nonneg_left (r.afterMiss no step)
    (r.weight_pos h (i+1) y)).trans ((mul_le_mul_of_nonneg_right u (dust_pos k).le).trans e)
  rw [mul_sub,show r.weight a (i+1) y*r.total (i+1) y = r.reserve a (i+1) y by
    rw [weight,div_mul_cancel₀ _ (r.total_pos _ _).ne']] at w
  apply le_of_mul_le_mul_right _ d
  rw [add_mul,div_mul_cancel₀ _ d.ne']
  linarith only [w]

end Roster
end BorderRank.Exceptional.Line
