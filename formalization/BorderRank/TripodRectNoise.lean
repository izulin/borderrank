import BorderRank.TripodRectFirst

/-! Rectangular second moments and cancellation between shape and price. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1500000
variable {g : Direction} {as : List Move} {d : Triple} {h H ε : ℝ}

theorem Batch.corr_square (ha : Batch g as d h ε) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖corr g h d x u‖^2) ≤
      R g^2*(10^14*(H^2*‖d‖^2+ε)) := by
  have hp := ha.time_nonneg
  have h₁ (u : Tracked) :
      ‖corr g h d x u‖^2 ≤
      R g^2*(10^5*(H^2*‖d‖^2+‖d‖^2*‖u.M‖^2+‖err g h d x u‖^2)) := by
    have h₂ := (mul_le_of_le_one_right hp hs).trans hh
    have h₃ : ‖corr g h d x u‖ ≤
        R g*(144*H*‖d‖ + 48*‖d‖*‖u.M‖ + 12*‖err g h d x u‖) := by
      apply (proj_bound g _).trans
      rw [mul_assoc,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (R_pos g).le
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 12)).trans
      have hcen : ‖Move.centered x u‖ ≤ ‖u.M‖+2 :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (out_bound x u.pos))
      have hbr : ‖h • d + Move.centered x u‖ ≤ h*‖d‖+‖u.M‖+2 := by
        apply (norm_add_le _ _).trans
        rw [norm_smul,norm_of_nonneg hp]
        linarith
      unfold quadratic
      apply (mul_le_mul_of_nonneg_left (add_le_add ((gain_le d _).trans
        (mul_le_mul_of_nonneg_left hbr (by positivity))) le_rfl) (by norm_num : (0:ℝ) ≤ 12)).trans
      linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg d),
        mul_le_mul_of_nonneg_right hH (norm_nonneg d)]
    apply (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (sq3 _ _ _).trans
    linarith only [sq_nonneg (H*‖d‖),sq_nonneg (‖d‖*‖u.M‖),sq_nonneg ‖err g h d x u‖]
  apply ((Move.proxy as x).mono h₁).trans
  rw [Law.expect_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_mul]
  have h₂ := proxy_second as x
  rw [ha.time] at h₂
  have h₃ : h ≤ H^2 := hh.trans (le_self_pow₀ hH (by decide))
  linarith only [ha.error_square he x,
    mul_le_mul_of_nonneg_left (h₂.trans (by linarith : 3*h ≤ 3*H^2)) (sq_nonneg ‖d‖),
    sq_nonneg (H*‖d‖)]

def compensated (z : Triple) (h : ℝ) (d : Triple) (x y : Position) :=
  stepPrice z h x y + 4*dot (arm z*d) (stepShape z x y)

theorem compensated_eq (g : Direction) (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked} (hu : total u.M = 0) :
    compensated g.z h d x u.pos =
      4*dot (arm g.z*d) (h • d + outChange x u.pos + corr g h d x u) +
      dot (prices g.z) (err g h d x u) := by
  unfold compensated
  rw [X_eq g hd h x hu,V_eq g hd h x hu]
  simp only [Move.centered,outChange,dot_add,dot_sub,dot_smul]
  ring

theorem Batch.square (ha : Batch g as d h ε) (hd : total d = 0) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) :
    (Move.run as x).expect (fun y => compensated g.z h d x y^2) ≤
      R g^2*10^18*(‖d‖^2+H^2*‖d‖^4+ε) := by
  rw [← proxy_expect]
  have h₁ (u : Tracked) (hu : total u.M = 0) :
      compensated g.z h d x u.pos ^ 2 ≤
      4000*(H^2*‖d‖^4 + ‖d‖^2 + ‖d‖^2*‖corr g h d x u‖^2 + ‖err g h d x u‖^2) := by
    have hk : ‖h • d + outChange x u.pos + corr g h d x u‖ ≤
        H*‖d‖ + 2 + ‖corr g h d x u‖ := by
      apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_of_nonneg ha.time_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (out_bound x u.pos)
    rw [compensated_eq g hd h x hu,← sq_abs]
    have ha' := (arm_dot g d _).trans (mul_le_mul_of_nonneg_left hk (by positivity))
    have hb : |4*dot (arm g.z*d) (h • d+outChange x u.pos+corr g h d x u) +
        dot (prices g.z) (err g h d x u)| ≤
        12*(H*‖d‖^2 + 2*‖d‖ + ‖d‖*‖corr g h d x u‖) + 3*‖err g h d x u‖ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact add_le_add (by linarith only [ha']) (p_bound g _)
    apply (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans
    apply (sq2 _ _).trans
    linarith only [sq3 (H*‖d‖^2) (2*‖d‖) (‖d‖*‖corr g h d x u‖),
      sq_nonneg (H*‖d‖^2),sq_nonneg ‖d‖,sq_nonneg (‖d‖*‖corr g h d x u‖),
      sq_nonneg ‖err g h d x u‖]
  apply (Law.mono_on (proxy_center as x) h₁).trans
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_mul]
  have hd' : ‖d‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hs 2
  have h₅ : 0 ≤ H^2*‖d‖^4 + ‖d‖^2 + ε := by have := ha.nonneg; positivity
  linarith only [mul_le_mul_of_nonneg_left (ha.corr_square he hs hH hh x) (sq_nonneg ‖d‖),
    ha.error_square he x,mul_le_mul_of_nonneg_right hd' ha.nonneg,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' ha.nonneg) (sq_nonneg (R g)),
    le_mul_of_one_le_left h₅ (R2_ge g),
    sq_nonneg (H*‖d‖^2),sq_nonneg ‖d‖,ha.nonneg,
    mul_nonneg (sq_nonneg (R g)) (sq_nonneg (H*‖d‖^2)),
    mul_nonneg (sq_nonneg (R g)) (sq_nonneg ‖d‖),mul_nonneg (sq_nonneg (R g)) ha.nonneg]

theorem Batch.shape_square (ha : Batch g as d h ε) (hd : total d = 0) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) (i : Fin 3) :
    (Move.proxy as x).expect (fun u => (stepShape g.z x u.pos i - u.M i)^2) ≤
      R g^2*10^15*(H^2*‖d‖^2+ε) := by
  have h₁ (u : Tracked) (hu : total u.M = 0) :
      (stepShape g.z x u.pos i - u.M i)^2 ≤
      8*H^2*‖d‖^2 + 2*‖corr g h d x u‖^2 := by
    rw [X_eq g hd h x hu,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      add_right_comm,add_sub_cancel_right]
    apply (sq2 _ _).trans
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num))
      (coord_le d i) (abs_nonneg _) (by linarith)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) (coord_le (corr g h d x u) i) 2
    rw [sq_abs] at h₃
    rw [← abs_of_nonneg (show 0 ≤ 2*h by linarith [ha.time_nonneg]),← abs_mul] at h₂
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₄
    linarith only [h₃,h₄]
  apply (Law.mono_on (proxy_center as x) h₁).trans
  rw [Law.expect_add,Law.expect_const,Law.expect_mul]
  linarith only [ha.corr_square he hs hH hh x,sq_nonneg (H*‖d‖),ha.nonneg,
    le_mul_of_one_le_left (sq_nonneg (H*‖d‖)) (R2_ge g),mul_nonneg (sq_nonneg (R g)) ha.nonneg]

end BorderRank.Tripod.Capped.Rect
