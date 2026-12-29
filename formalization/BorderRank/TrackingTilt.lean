import BorderRank.TrackingCoordinates

/-! The quadratic correction for a run in Appendix K. Only the price
of the short side enters the cost of correcting the imbalance. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape

theorem price_difference (g : Direction) :
    prices g.z 2 - prices g.z 1 = prices g.z 0 * (g.z 1 - g.z 2) / g.z 0 := by
  have p := g.positive 0
  have q := g.positive 1
  have r := g.positive 2
  have ht := g.normalized
  norm_num [prices,side,Fin.reduceAdd]
  unfold total at ht
  field_simp
  linear_combination 2*(g.z 1 - g.z 2)*ht

theorem tilt_gain (g : Direction) (m : Triple) :
    dot (prices g.z) (gain tilt m) = 2 * prices g.z 0 *
      (m 2 - m 1 + (g.z 1 - g.z 2) * m 0 / g.z 0) := by
  norm_num [dot,gain,tilt,Move.unit,Fin.reduceAdd]
  linear_combination 2*m 0*price_difference g

theorem leading_tilt (g : Direction) (m : Triple) (u ξ : ℝ) :
    leading g.z (ξ • tilt) m u =
      u • side g.z + (2*u*ξ) • axis g + gain g.z m +
        (-4*u*ξ^2) • Move.unit 0 + ξ • gain tilt m := by
  rw [leading_expand,gain_add,gain_add,gain_smul,gain_self,gain_smul,gain_smul,
    gain_add,gain_smul,gain_smul,gain_symm (ξ • tilt) tilt,gain_smul,tilt_cost,
    gain_symm (ξ • tilt) m,gain_smul,gain_symm m tilt]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis]
  ring

theorem price_tilt (g : Direction) {m : Triple} (hm : total m = 0) (u ξ : ℝ) :
    dot (prices g.z) (leading g.z (ξ • tilt) m u) - u =
      prices g.z 0 * (-4*u*ξ^2 + 2*ξ*(m 2 - m 1 + (g.z 1 - g.z 2)*m 0 / g.z 0)) := by
  rw [leading_tilt,dot_add,dot_add,dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_smul,
    price_normalized _ g.positive g.normalized,axis_free,price_gain _ _ g.positive g.normalized,
    hm,tilt_gain]
  simp [dot,Move.unit]
  ring

theorem tilt_charge (g : Direction) {m : Triple} (hm : total m = 0) {u : ℝ} (hu : 0 ≤ u)
    (ξ : ℝ) :
    |dot (prices g.z) (leading g.z (ξ • tilt) m u) - u| ≤
      prices g.z 0 * (4*u*ξ^2 + 2*|ξ| *(2*‖m‖ + ‖m‖ / g.c)) := by
  have h : |g.z 1-g.z 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [g.upper 1,g.upper 2,g.positive 1,g.positive 2]
  rw [price_tilt g hm,abs_mul,abs_of_nonneg (g.price_nonneg 0)]
  apply mul_le_mul_of_nonneg_left _ (g.price_nonneg 0)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (2*ξ),abs_mul (2:ℝ),abs_of_nonneg (sq_nonneg ξ),
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonpos (by linarith : -4*u ≤ 0)]
  apply add_le_add (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · linarith [coord_le m 1,coord_le m 2]
  rw [abs_div,abs_mul,abs_of_pos (g.positive 0)]
  exact div_le_div₀ (norm_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) h).trans (coord_le m 0))
    g.pos (by linarith [g.lower 0,g.pos])

theorem mean_tilt (g : Direction) (u ξ : ℝ) :
    leading g.z (ξ • tilt) 0 u =
      u • side g.z + (2*u*ξ) • axis g + (-4*u*ξ^2) • Move.unit 0 := by
  have zero (a : Triple) : gain a 0 = 0 := by funext i;simp [gain]
  rw [leading_tilt,zero,zero,smul_zero,add_zero,add_zero]

end BorderRank.Tracking
