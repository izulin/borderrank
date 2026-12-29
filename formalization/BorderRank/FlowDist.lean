import BorderRank.FlowMotion
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale Steering GoodPath
open Shape (Direction)


theorem dist_low (g : Shape.Direction) (y : Triple) : ‖y‖^2 ≤ 2 * dist g.z y := by
  apply (norm_square_bound y).trans
  unfold dist met
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc,le_div_iff₀ (by linarith [g.positive i] : 0 < 4*g.z i)]
  linarith only [mul_le_mul_of_nonneg_left (g.upper i) (sq_nonneg (y i))]

theorem dist_nonneg (g : Shape.Direction) (y : Triple) : 0 ≤ dist g.z y :=
  by linarith only [dist_low g y,sq_nonneg ‖y‖]

theorem dist_ge (g : Shape.Direction) (y : Triple) : ‖y‖^2/4 ≤ dist g.z y :=
  by linarith only [dist_low g y,sq_nonneg ‖y‖]

theorem skew_le (g : Shape.Direction) (y : Triple) : |skew g.z y| ≤ 10*dist g.z y := by
  change |dot (arm g.z*y) y - dist g.z y/2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [dist_low g y,abs_le.mp (arm_dot g y y),dist_nonneg g y]

theorem offset_total (g : Shape.Direction) (α : ℝ) (x : Position) : total (offset g.z α x) = 0 := by
  rw [offset,total_sub,total_smul,total_coordinate g.positive g.normalized]
  norm_num [total,axis]

theorem dist_upper (g : Shape.Direction) (y : Triple) {L : ℝ} (h : 1 ≤ L*g.c)
    (hL : 1 ≤ L) : dist g.z y ≤ 3*L*‖y‖^2 := by
  have hl := zero_lt_one.trans_le hL
  have hp (i : Fin 3) : y i*y i/(4*g.z i) ≤ L*‖y‖^2 := by
    have h₁ := g.positive i
    rw [div_le_iff₀ (by positivity)]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (coord_le y i) 2
    rw [sq_abs] at h₂
    have h₃ : 1 ≤ L*(4*g.z i) := by
      linarith only [mul_le_mul_of_nonneg_left (g.lower i) hl.le,h]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖y‖)]
  rw [dist,met,Fin.sum_univ_three]
  linarith only [hp 0,hp 1,hp 2]

theorem start_radius (g : Shape.Direction) (o : Fin 3) {L M α : ℝ} (h : 1 ≤ L*g.c)
    (hL : 1 ≤ L) (hm : 1 ≤ M) (ha : 0 ≤ α) (ha' : α ≤ √M) :
    dist g.z (offset g.z α ⟨o,0⟩) ≤ 100*L*M := by
  have he : proj g.z 0 = 0 := by funext i; simp [proj,dot]
  have haxis : ‖axis‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [norm_eq_abs]
    unfold axis
    split <;> norm_num
  have hy : ‖offset g.z α ⟨o,0⟩‖ ≤ 3*√M := by
    rw [offset,coordinate,he,zero_add]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_eq_abs,abs_of_nonneg ha]
    linarith only [norm_sub_le (Move.unit o) g.z,Move.unit_le o,g.small,ha',
      mul_le_of_le_one_right ha haxis,one_le_sqrt.mpr hm]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [mul_pow,sq_sqrt (zero_le_one.trans hm)] at h₂
  apply (dist_upper _ _ h hL).trans
  linarith only [mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hL),
    mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans hm)]

end BorderRank.Tripod.Capped.Rect.HeatFlow
