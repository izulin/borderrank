import BorderRank.SteeringMartingaleShapeConstants

/-! Appendix K. Coordinates for imbalance and width with the short
side first. The definitions also cover unequal long sides. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape

def tilt : Triple := Move.unit 1 - Move.unit 2
def axis (g : Direction) : Triple := gain g.z tilt
def transverse (g : Direction) : Triple :=
  Move.unit 0 - prices g.z 0 • side g.z
def longRate (g : Direction) (y : Triple) :=
  (y 1 + y 2) / (side g.z 1 + side g.z 2)
def imbalance (g : Direction) (y : Triple) :=
  (side g.z 1 * longRate g y - y 1) / (2*g.z 0)
def offset (g : Direction) (y : Triple) :=
  y 0 - longRate g y * side g.z 0 - imbalance g y * axis g 0

theorem tilt_total : total tilt = 0 := by rw [tilt,total_sub,total_unit,total_unit,sub_self]

theorem tilt_cost : gain tilt tilt = (-4:ℝ) • Move.unit 0 := by
  funext i
  fin_cases i <;> norm_num [gain,tilt,Move.unit,Fin.reduceAdd]

theorem axis_eq (g : Direction) :
    axis g 0 = 2*(g.z 2-g.z 1) ∧ axis g 1 = -2*g.z 0 ∧ axis g 2 = 2*g.z 0 := by
  norm_num [axis,gain,tilt,Move.unit,Fin.reduceAdd]
  ring

theorem axis_free (g : Direction) : dot (prices g.z) (axis g) = 0 :=
  (price_gain _ _ g.positive g.normalized).trans tilt_total

theorem side_pos (g : Direction) (i : Fin 3) : 0 < side g.z i :=
  (sq_pos_of_pos g.pos).trans_le (g.side_ge i)

theorem long_formula (g : Direction) (y : Triple) :
    longRate g y * (side g.z 1 + side g.z 2) = y 1 + y 2 :=
  div_mul_cancel₀ _ (add_pos (side_pos g 1) (side_pos g 2)).ne'

theorem imbalance_formula (g : Direction) (y : Triple) :
    imbalance g y * (2*g.z 0) = side g.z 1 * longRate g y - y 1 :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) (g.positive 0)).ne'

theorem raw_coordinates (g : Direction) (y : Triple) :
    y = longRate g y • side g.z + imbalance g y • axis g + offset g y • Move.unit 0 := by
  funext i
  fin_cases i <;> norm_num [Move.unit]
  · unfold offset
    ring
  · rw [(axis_eq g).2.1]
    linarith only [imbalance_formula g y]
  rw [(axis_eq g).2.2]
  linarith only [imbalance_formula g y,long_formula g y]

theorem coordinates (g : Direction) (y : Triple) :
    y = dot (prices g.z) y • side g.z + imbalance g y • axis g +
      offset g y • transverse g := by
  have h : dot (prices g.z) y = longRate g y + offset g y * prices g.z 0 := by
    have u := congrArg (dot (prices g.z)) (raw_coordinates g y)
    rw [dot_add,dot_add,dot_smul,dot_smul,dot_smul,axis_free g,
      price_normalized _ g.positive g.normalized] at u
    simpa [dot,Move.unit] using u
  rw [h]
  refine (raw_coordinates g y).trans ?_
  funext i
  simp only [transverse,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem unit_coord (g : Direction) :
    imbalance g (Move.unit 0) = 0 ∧ offset g (Move.unit 0) = 1 := by
  simp [imbalance,offset,longRate,Move.unit]

theorem axis_coord (g : Direction) :
    imbalance g (axis g) = 1 ∧ offset g (axis g) = 0 := by
  have h : longRate g (axis g) = 0 := by
    rw [longRate,(axis_eq g).2.1,(axis_eq g).2.2]
    ring
  have e : imbalance g (axis g) = 1 := by
    rw [imbalance,h,(axis_eq g).2.1]
    have p := g.positive 0
    field_simp
    ring
  exact ⟨e,by simp [offset,e,h]⟩

theorem imb_bound (g : Direction) (y : Triple) :
    |imbalance g y| ≤ ‖y‖ / g.c := by
  have h₁ := side_pos g 1
  have h₂ := side_pos g 2
  have pc := g.pos
  have p := g.positive 0
  have e : imbalance g y =
      (side g.z 1 * y 2 - side g.z 2 * y 1) /
        ((side g.z 1 + side g.z 2) * (2*g.z 0)) := by
    rw [imbalance,longRate]
    field_simp
    ring
  rw [e,abs_div,abs_of_pos (by positivity : 0 <
    (side g.z 1+side g.z 2)*(2*g.z 0)),div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂]
  calc
    _ ≤ (side g.z 1+side g.z 2)*‖y‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (coord_le y 2) h₁.le)
        (mul_le_mul_of_nonneg_left (coord_le y 1) h₂.le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pc]
      linarith only [mul_le_mul_of_nonneg_left
        (show g.c ≤ 2*g.z 0 by linarith [g.lower 0])
        (show 0 ≤ (side g.z 1+side g.z 2)*‖y‖ by positivity)]

theorem offset_bound (g : Direction) (y : Triple) :
    |offset g y| ≤ (1+1/g.c^2+1/g.c)*‖y‖ := by
  have pc := g.pos
  have h₁ := side_pos g 1
  have h₂ := side_pos g 2
  have ll : |longRate g y| ≤ ‖y‖/g.c^2 := by
    rw [longRate,abs_div,abs_of_pos (add_pos h₁ h₂),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have a : |y 1 + y 2| ≤ 2*‖y‖ := (abs_add_le _ _).trans
      (by linarith [coord_le y 1,coord_le y 2])
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg g.c),
      mul_le_mul_of_nonneg_left (g.side_ge 1) (norm_nonneg y),
      mul_le_mul_of_nonneg_left (g.side_ge 2) (norm_nonneg y)]
  have a : |axis g 0| ≤ 1 := by
    rw [(axis_eq g).1,abs_le]
    constructor <;> linarith [g.upper 1,g.upper 2,g.positive 1,g.positive 2]
  unfold offset
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  rw [add_mul,add_mul,one_mul,one_div_mul_eq_div,one_div_mul_eq_div]
  linarith only [coord_le y 0, ll,imb_bound g y,
    mul_le_of_le_one_right (abs_nonneg (longRate g y)) (g.side_le 0),
    mul_le_of_le_one_right (abs_nonneg (imbalance g y)) a]

end BorderRank.Tracking
