import BorderRank.TripodFirst

/-! Quantitative second moments of the coordinate correction. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath
set_option maxHeartbeats 1500000
variable {as : List Move} {d : Triple} {h H ε : ℝ} {x : Position}

theorem norm_square_bound (v : Triple) : ‖v‖^2 ≤ ∑ i, v i ^2 := by
  have hn : 0 ≤ ∑ i, v i ^2 := sum_nonneg (fun i _ => sq_nonneg _)
  rw [← Real.le_sqrt (norm_nonneg _) hn]
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hn,sq_abs]
  exact single_le_sum (f := fun j => v j ^2) (fun _ _ => by positivity) (mem_univ i)

theorem proxy_second (as : List Move) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖u.M‖^2) ≤ 3*Move.duration as := by
  apply le_trans ((Move.proxy as x).mono (fun u => norm_square_bound u.M))
  rw [Law.expect_sum,Fin.sum_univ_three]
  have h (i : Fin 3) : (Move.proxy as x).expect (fun u => u.M i^2) ≤ Move.duration as := by
    simpa [Move.proxy] using (Move.moment_walk as ⟨x,0⟩ i).1
  linarith only [h 0,h 1,h 2]

theorem sq2 (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by
  linarith only [sq_nonneg (u-v)]

theorem sq3 (u v w : ℝ) : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
  linarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]

theorem Block.corr_square (ha : Block as d h ε) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖correction h d x u‖^2) ≤
      10^14*(H^2*‖d‖^2+ε) := by
  have hp := ha.time_nonneg
  have h₁ (u : Tracked) :
      ‖correction h d x u‖^2 ≤
      10^5*(H^2*‖d‖^2+‖d‖^2*‖u.M‖^2+‖errorVector h d x u‖^2) := by
    have h₂ := (mul_le_of_le_one_right hp hs).trans hh
    have h₃ : ‖correction h d x u‖ ≤
        144*H*‖d‖ + 48*‖d‖*‖u.M‖ + 12*‖errorVector h d x u‖ := by
      apply (corr_le hp _ _ _).trans
      linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg d),
        mul_le_mul_of_nonneg_right hH (norm_nonneg d)]
    apply (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
    apply (sq3 _ _ _).trans
    linarith only [sq_nonneg (H*‖d‖),sq_nonneg (‖d‖*‖u.M‖),sq_nonneg ‖errorVector h d x u‖]
  apply ((Move.proxy as x).mono h₁).trans
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_mul]
  have h₂ := proxy_second as x
  rw [ha.time] at h₂
  have h₃ : h ≤ H^2 := hh.trans (le_self_pow₀ hH (by decide))
  linarith only [ha.error_square he x,
    mul_le_mul_of_nonneg_left (h₂.trans (by linarith : 3*h ≤ 3*H^2)) (sq_nonneg ‖d‖),
    sq_nonneg (H*‖d‖)]

def compensated (h : ℝ) (d : Triple) (x y : Position) :=
  stepPrice h x y + 3/2*dot d (stepShape x y)

theorem compensated_eq (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked} (hu : total u.M = 0) :
    compensated h d x u.pos =
      3/2*dot d (h • d + outChange x u.pos + correction h d x u) +
      dot (prices thirds) (errorVector h d x u) := by
  unfold compensated
  rw [X_eq hd h x hu,V_eq hd h x hu]
  simp only [Move.centered,outChange,dot_add,dot_sub,dot_smul]
  ring

theorem Block.square (ha : Block as d h ε) (hd : total d = 0) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) :
    (Move.run as x).expect (fun y => compensated h d x y^2) ≤
      10^17*(‖d‖^2+H^2*‖d‖^4+ε) := by
  rw [← proxy_expect]
  have h₁ (u : Tracked) (hu : total u.M = 0) :
      compensated h d x u.pos ^ 2 ≤
      600*(H^2*‖d‖^4 + ‖d‖^2 + ‖d‖^2*‖correction h d x u‖^2 + ‖errorVector h d x u‖^2) := by
    have hk : ‖h • d + outChange x u.pos + correction h d x u‖ ≤
        H*‖d‖ + 2 + ‖correction h d x u‖ := by
      apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_of_nonneg ha.time_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (out_bound x u.pos)
    rw [compensated_eq hd h x hu,← sq_abs]
    have ha' := (dot_le d _).trans (mul_le_mul_of_nonneg_left hk (by positivity))
    have hb : |3/2*dot d (h • d+outChange x u.pos+correction h d x u) +
        dot (prices thirds) (errorVector h d x u)| ≤
        9/2*(H*‖d‖^2 + 2*‖d‖ + ‖d‖*‖correction h d x u‖) + 3*‖errorVector h d x u‖ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
      exact add_le_add (by linarith only [ha']) (p_bound _)
    apply (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans
    apply (sq2 _ _).trans
    linarith only [sq3 (H*‖d‖^2) (2*‖d‖) (‖d‖*‖correction h d x u‖),
      sq_nonneg (H*‖d‖^2),sq_nonneg ‖d‖,sq_nonneg (‖d‖*‖correction h d x u‖),
      sq_nonneg ‖errorVector h d x u‖]
  apply (Law.mono_on (proxy_center as x) h₁).trans
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_mul]
  have hd' : ‖d‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hs 2
  linarith only [mul_le_mul_of_nonneg_left (ha.corr_square he hs hH hh x) (sq_nonneg ‖d‖),
    ha.error_square he x,mul_le_mul_of_nonneg_right hd' ha.nonneg,
    sq_nonneg (H*‖d‖^2),sq_nonneg ‖d‖,ha.nonneg]

theorem Block.shape_square (ha : Block as d h ε) (hd : total d = 0) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) (i : Fin 3) :
    (Move.proxy as x).expect (fun u => (stepShape x u.pos i - u.M i)^2) ≤
      10^15*(H^2*‖d‖^2+ε) := by
  have h₁ (u : Tracked) (hu : total u.M = 0) :
      (stepShape x u.pos i - u.M i)^2 ≤
      8*H^2*‖d‖^2 + 2*‖correction h d x u‖^2 := by
    rw [X_eq hd h x hu,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      add_right_comm,add_sub_cancel_right]
    apply (sq2 _ _).trans
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num))
      (coord_le d i) (abs_nonneg _) (by linarith)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) (coord_le (correction h d x u) i) 2
    rw [sq_abs] at h₃
    rw [← abs_of_nonneg (show 0 ≤ 2*h by linarith [ha.time_nonneg]),← abs_mul] at h₂
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₄
    linarith only [h₃,h₄]
  apply (Law.mono_on (proxy_center as x) h₁).trans
  rw [Law.expect_add,Law.expect_const,Law.expect_mul]
  linarith only [ha.corr_square he hs hH hh x,sq_nonneg (H*‖d‖),ha.nonneg]

end BorderRank.Tripod.Capped
