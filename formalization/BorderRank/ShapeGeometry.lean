import BorderRank.ShapeTerminal

/-! Geometry near the transition. We track the unrounded real logs,
with the short wire in position zero. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {x y z W s C : ℝ}

def q (x y : ℝ) := x*y/(x+y)

theorem scale {r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    q (r*x) (r*y) = r*q x y := by
  unfold q
  field_simp

theorem q_left {a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : x ≤ a) :
    q a y - q x y ≤ a-x ∧ q x y ≤ q a y := by
  have p := hx.trans_le ha
  unfold q
  constructor
  · field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a*x+a*y+x*y by positivity)]
  · field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) hy.le]

theorem q_comm (x y : ℝ) : q x y = q y x := by unfold q;ring

theorem q_dist {a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    q x y ≤ q a b + |a-x| + |b-y| := by
  have h {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      q u v ≤ q w v + |w-u| := by
    rcases le_total u w with l|l
    · exact (q_left hu hv l).2.trans (le_add_of_nonneg_right (abs_nonneg _))
    have e := (q_left hw hv l).1
    linarith [neg_le_abs (w-u)]
  linarith only [h hx hy ha, h hy ha hb, q_comm a y, q_comm a b]

theorem identity (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    curve x y z - x - y = (z-q x y)^2/(4*z) * ((x+y)^2/(x*y)) := by
  unfold q curve
  field_simp
  ring

theorem gap_lo (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (z-q x y)^2 ≤ (curve x y z - x - y)*z := by
  rw [identity hx hy hz]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (z-q x y)) (sq_nonneg (x-y))]

theorem gap_hi (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (zx : z ≤ x) (zy : z ≤ y) (st : x*y ≤ z*(x+y)) :
    curve x y z ≤ 3*(x+y) := by
  have e : x*z ≤ x*y := by gcongr
  have d : y*z ≤ x*y := by rw [mul_comm];gcongr
  · unfold curve
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ x*y+x*z+y*z)
      (by linarith : x*y+x*z+y*z ≤ 3*(x*y)) 2, mul_le_mul_of_nonneg_left st
        (show 0 ≤ x*y by positivity),sq_nonneg (x*y)]

theorem long_sides (g : Direction) :
    1-side g.z 1-side g.z 2 = (1-2*g.z 0)^2 := by
  have h := g.normalized
  unfold total at h
  change 1-4*g.z 2*g.z 0-4*g.z 0*g.z 1 = _
  linarith only [congrArg (fun a : ℝ => a * g.z 0) h]

theorem correction (g : Direction) (v : Triple) (e : total v = 0) :
    gain g.z v 1 + gain g.z v 2 = 2*v 0*(1-2*g.z 0) := by
  have h := g.normalized
  unfold total at h e
  change 2*(g.z 2*v 0+g.z 0*v 2)+2*(g.z 0*v 1+g.z 1*v 0) = _
  linarith only [congrArg (fun a : ℝ => a * v 0) h,congrArg (fun a : ℝ => a * g.z 0) e]

theorem direction_lo (g : Direction) (i : Fin 3) :
    36*g.c^2 ≤ side g.z i := by
  have e := mul_le_mul (g.lower (i+1)) (g.lower (i+2)) (by linarith [g.pos])
    (g.positive _).le
  unfold side
  linarith only [e]

theorem gain_bound (g : Direction) {v : Triple} {R : ℝ} (h : ∀ i, |v i| ≤ R)
    (i : Fin 3) : |gain g.z v i| ≤ 2*R := by
  have e (j k) : |g.z j * v k| ≤ 1/2*R := by
    rw [abs_mul,abs_of_pos (g.positive _)]
    exact mul_le_mul (g.upper _) (h k) (abs_nonneg _) (by norm_num)
  unfold gain
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (g.z (i+1)*v (i+2)) (g.z (i+2)*v (i+1)),
    e (i+1) (i+2),e (i+2) (i+1)]

end BorderRank.Steering.Edge
