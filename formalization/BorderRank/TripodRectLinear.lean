import BorderRank.TripodRectSchedule
import BorderRank.TripodPhase

/-! Linearization around the direction g. The prices are bounded by one
even at a boundary direction. The only amplification comes from changing
to the unwhitened coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1200000
variable {g : Direction} {as : List Move} {d : Triple} {h H ε : ℝ}

def R (g : Direction) := 1/g.c^2

theorem R_ge (g : Direction) : 1 ≤ R g :=
  (one_le_div (pow_pos g.pos 2)).mpr (pow_le_one₀ g.pos.le g.c_le)

theorem R_pos (g : Direction) : 0 < R g := zero_lt_one.trans_le (R_ge g)

theorem R_sq (g : Direction) : R g ≤ R g ^ 2 := le_self_pow₀ (R_ge g) (by decide)

theorem R2_ge (g : Direction) : 1 ≤ R g ^ 2 := one_le_pow₀ (R_ge g)

theorem price_le (g : Direction) (i : Fin 3) : prices g.z i ≤ 1 := by
  have ht : g.z i+g.z (i+1)+g.z (i+2) = 1 := by
    have hh := g.normalized
    unfold total at hh
    fin_cases i <;> norm_num [Fin.reduceAdd] <;> linarith
  have h₁ := g.positive (i+1)
  have h₂ := g.positive (i+2)
  rw [prices,side,div_le_iff₀ (by positivity)]
  linarith only [ht,mul_nonneg (sub_nonneg.mpr (g.upper (i+1))) (sub_nonneg.mpr (g.upper (i+2)))]

theorem p_le (g : Direction) : ‖prices g.z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_eq_abs,abs_of_nonneg (g.price_nonneg i)]
  exact price_le g i

theorem arm_le (g : Direction) (d : Triple) : ‖arm g.z*d‖ ≤ ‖d‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Pi.mul_apply,norm_eq_abs,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (coord_le d i)
  unfold arm
  rw [abs_le]
  constructor <;> linarith [price_le g (i+1),price_le g (i+2),
    g.price_nonneg (i+1),g.price_nonneg (i+2),price_le g i,g.price_nonneg i]

theorem arm_dot (g : Direction) (d v : Triple) :
    |dot (arm g.z*d) v| ≤ 3*‖d‖*‖v‖ :=
  (dot_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (arm_le g d) (by norm_num)) (norm_nonneg _))

theorem p_bound (g : Direction) (v : Triple) : |dot (prices g.z) v| ≤ 3*‖v‖ :=
  (dot_le _ _).trans (by linarith only [mul_le_mul_of_nonneg_right (p_le g) (norm_nonneg v)])

theorem proj_bound (g : Direction) (v : Triple) : ‖proj g.z v‖ ≤ 12*R g*‖v‖ := by
  have h₂ : ‖fun i => (side g.z i)⁻¹‖ ≤ R g := by
    apply (pi_norm_le_iff_of_nonneg (R_pos g).le).mpr
    intro i
    have ha := g.positive (i+1)
    have hb := g.positive (i+2)
    have hp := g.pos
    unfold R side
    rw [norm_eq_abs,abs_of_pos (by positivity),← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul (g.lower (i+1)) (g.lower (i+2)) (by positivity) ha.le,sq_nonneg g.c]
  apply (proj_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold normProj
  apply (mul_le_of_le_one_left (by positivity) g.small).trans
  linarith [p_le g,R_ge g]

theorem shape_eq (g : Direction) (x y : Position) :
    stepShape g.z x y = proj g.z (y.gain-x.gain) + outChange x y := by
  rw [stepShape,coordinate,coordinate,outChange,proj_sub]
  abel

theorem step_bounds (g : Direction) (ht : Move.duration as = h) (hh : h ≤ H)
    (hH : 1 ≤ H) (x : Position) :
    (Move.run as x).All (fun y => ‖stepShape g.z x y‖ ≤ 26*R g*H ∧
      |stepPrice g.z h x y| ≤ 7*H) := by
  apply all_imp (move_limit as x)
  intro y hy
  rw [ht] at hy
  constructor
  · rw [shape_eq]
    apply (norm_add_le _ _).trans
    linarith only [proj_bound g (y.gain-x.gain),out_bound x y,
      mul_le_mul_of_nonneg_left (hy.trans (show 2*h ≤ 2*H by linarith)) (R_pos g).le,
      one_le_mul_of_one_le_of_one_le (R_ge g) hH]
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ h from (Move.duration_nonneg _).trans ht.le)]
    linarith [p_bound g (y.gain-x.gain)]

def err (g : Direction) (h : ℝ) (d : Triple) (x : Position) (u : Tracked) :=
  u.pos.gain - x.gain - leading g.z d (Move.centered x u) h

def corr (g : Direction) (h : ℝ) (d : Triple) (x : Position) (u : Tracked) :=
  proj g.z (quadratic h d x u + err g h d x u)

theorem X_eq (g : Direction) (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked}
    (hu : total u.M = 0) :
    stepShape g.z x u.pos = (2*h) • d + u.M + corr g h d x u := by
  have he : u.pos.gain - x.gain = leading g.z d (Move.centered x u) h + err g h d x u :=
    by rw [err,add_sub_cancel]
  rw [shape_eq,he,proj_add,leading_proj g.positive g.normalized hd (Move.centered_total x u hu),
    corr,quadratic,proj_add,Move.centered,outChange]
  abel

theorem dot_gain_eq (z : Triple) (hd : total d = 0) {v : Triple} (hv : total v = 0) :
    dot (prices z) (Steering.gain d v) = -4*dot (arm z*d) v := by
  have h₁ : d 0 = -d 1-d 2 := by unfold total at hd;linarith
  have h₂ : v 0 = -v 1-v 2 := by unfold total at hv;linarith
  simp only [dot,Steering.gain,arm,Pi.mul_apply,Fin.reduceAdd,h₁,h₂]
  ring

theorem V_eq (g : Direction) (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked}
    (hu : total u.M = 0) :
    stepPrice g.z h x u.pos = -4*dot (arm g.z*d) (h • d + Move.centered x u) +
      dot (prices g.z) (err g h d x u) := by
  have he : u.pos.gain - x.gain = leading g.z d (Move.centered x u) h + err g h d x u :=
    by rw [err,add_sub_cancel]
  have hm : total (h • d + Move.centered x u) = 0 := by
    rw [total_add,total_smul,hd,Move.centered_total x u hu,mul_zero,add_zero]
  rw [stepPrice,he,dot_add,leading_price g.positive g.normalized hd (Move.centered_total x u hu),
    ← gain_priceChange,dot_gain_eq _ hd hm]
  ring

theorem err_eq (g : Direction) (h : ℝ) (d : Triple) (x : Position) :
    err g h d x = errorVector h (g.z+d-thirds) x := by
  funext u
  simp [err,errorVector,leading]

theorem Batch.nonneg (ha : Batch g as d h ε) : 0 ≤ ε := ha.base.nonneg
theorem Batch.time_nonneg (ha : Batch g as d h ε) : 0 ≤ h := ha.base.time_nonneg
theorem Batch.time (ha : Batch g as d h ε) : Move.duration as = h := ha.base.time

theorem Batch.avg_error (ha : Batch g as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (err g h d x)‖ ≤ 1024*ε := by
  rw [err_eq]; exact ha.base.avg_error x

theorem Batch.error_square (ha : Batch g as d h ε) (he : ε ≤ 1) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖err g h d x u‖^2) ≤ 10^9*ε := by
  rw [err_eq]; exact ha.base.error_square he x

end BorderRank.Tripod.Capped.Rect
