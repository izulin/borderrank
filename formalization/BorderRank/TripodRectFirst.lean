import BorderRank.TripodRectLinear

/-! Mean increments and the entering-output correction at general direction. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1500000
variable {g : Direction} {as : List Move} {d : Triple} {h H ε : ℝ}

theorem Batch.avg_quadratic (ha : Batch g as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (quadratic h d x)‖ ≤ 4*‖d‖*(h*‖d‖+2) := by
  unfold quadratic
  rw [avg_gain,avg_add,avg_const]
  apply (gain_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_of_nonneg ha.time_nonneg]
  exact add_le_add le_rfl (avg_centered_le _ _)

theorem Batch.mean (ha : Batch g as d h ε) (hd : total d = 0) (x : Position) :
    ‖avg (Move.run as x) (stepShape g.z x) - (2*h) • d‖ ≤ 13000*R g*(‖d‖+h*‖d‖^2+ε) := by
  have he : avg (Move.run as x) (stepShape g.z x) =
      avg (Move.proxy as x) (fun u => (2*h) • d + u.M + corr g h d x u) := by
    funext i
    unfold avg
    rw [← proxy_expect]
    exact expect_eq (proxy_center _ _) (fun u hu => congrFun (X_eq g hd h x hu) i)
  rw [he,avg_add,avg_add,avg_const,avg_M,add_zero,add_sub_cancel_left]
  unfold corr
  rw [avg_proj,avg_add]
  apply (proj_bound g _).trans
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (show (0:ℝ) ≤ 12*R g by have := R_pos g; positivity)).trans
  rw [mul_assoc,mul_assoc, mul_left_comm (12:ℝ),mul_left_comm (13000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (R_pos g).le
  linarith only [ha.avg_error x,ha.avg_quadratic x,ha.nonneg,
    norm_nonneg d,mul_nonneg ha.time_nonneg (sq_nonneg ‖d‖)]

/-- The uncorrected endpoint term, before combining two blocks. -/
def entrance (z : Triple) (x : Position) := Move.unit x.out - z

theorem Batch.output_center (ha : Batch g as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (Move.centered x) - (1-exp (-h)) • entrance g.z x‖ ≤
      ‖d‖+42*ε := by
  rw [avg_centered]
  have h₀ := ha.nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖d‖+42*ε)).mpr
  intro i
  have he := ha.base.output i x
  rw [add_sub_cancel] at he
  unfold outDev at he
  rw [Law.expect_sub,Law.expect_const,Pi.add_apply] at he
  have hc := mul_le_mul_of_nonneg_left (coord_le d i)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha.time_nonneg)))
  have h₁ : |(1-exp (-h))*d i| ≤ ‖d‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha.time_nonneg)))]
    exact hc.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [exp_pos (-h)]))
  simp only [Real.norm_eq_abs,Pi.sub_apply,avg,Pi.smul_apply,smul_eq_mul,entrance]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp h₁]

theorem Batch.price (ha : Batch g as d h ε) (hd : total d = 0) (hs : ‖d‖ ≤ 1)
    (x : Position) :
    |(Move.run as x).expect (stepPrice g.z h x) + 4*h*dot (arm g.z*d) d +
      4*(1-exp (-h))*dot (arm g.z*d) (entrance g.z x)| ≤ 4000*(‖d‖^2+ε) := by
  rw [← proxy_expect]
  have he := expect_eq (proxy_center as x)
    (f := fun u => stepPrice g.z h x u.pos)
    (g := fun u => -4*dot (arm g.z*d) (h • d + Move.centered x u) +
      dot (prices g.z) (err g h d x u))
    (fun u hu => V_eq g hd h x hu)
  rw [he,Law.expect_add,Law.expect_mul,avg_dot,avg_dot,avg_add,avg_const,dot_add,dot_smul]
  have hh := (arm_dot g d _).trans (mul_le_mul_of_nonneg_left (ha.output_center x) (by positivity))
  rw [dot_sub,dot_smul] at hh
  have hv := (p_bound g _).trans (mul_le_mul_of_nonneg_left (ha.avg_error x) (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hv,ha.nonneg,
    sq_nonneg ‖d‖,mul_le_mul_of_nonneg_right hs ha.nonneg]

end BorderRank.Tripod.Capped.Rect
