import BorderRank.Tripod

/-!
# The strict triangle and the normalized arms

Put the smallest log side first. Thus the first leg has largest dimension.
We derive the contact shape from the strict branch of the rectangular
exponent formula and give its inverse construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod
variable {x y z t u v : ℝ}

theorem realize {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (sum : t+u+v = 1) :
    ∃ h : Arms, h.t = t ∧ h.u = u ∧ h.v = v := by
  let D := 1/t + 1/u + 1/v - 1
  have pos : 0 < D := by
    have a := (one_lt_div ht).mpr (show t < 1 by linarith)
    unfold D
    linarith [show 0 < 1/u by positivity, show 0 < 1/v by positivity]
  let A := 1/D
  have ha : 0 < A := by unfold A; positivity
  have hm : harmonic (A/t) (A/u) (A/v) = A := by
    unfold harmonic
    field_simp
    linarith
  have hg : G (A/t) (A/u) (A/v) = 1 := by
    unfold G
    rw [hm]
    calc
      _ = A * D := by unfold D; ring
      _ = 1 := by unfold A; field_simp
  let h : Arms := ⟨A/t, A/u, A/v, by positivity, by positivity, by positivity, hg⟩
  have e : h.A = A := hm
  refine ⟨h, ?_, ?_, ?_⟩
  · unfold Arms.t
    rw [e]
    change A / (A/t) = t
    field_simp
  · unfold Arms.u
    rw [e]
    change A / (A/u) = u
    field_simp
  · unfold Arms.v
    rw [e]
    change A / (A/v) = v
    field_simp

/-- The curved branch of W in §4. -/
def curve (x y z : ℝ) := (x*y+x*z+y*z)^2/(4*x*y*z)

/-- First coordinate of the contact vector. -/
def coord (x y z : ℝ) := 1 - (2*y*z)/(x*y+x*z+y*z)

theorem coord_sum (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    coord x y z + coord y x z + coord z x y = 1 := by
  unfold coord
  rw [show y*x+y*z+x*z = x*y+x*z+y*z by ring, show z*x+z*y+x*y=x*y+x*z+y*z by ring]
  field_simp
  ring

theorem coord_dim (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    curve x y z * (1-(coord x y z)^2) = y+z := by
  unfold curve coord
  field_simp
  ring

theorem coord_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (strict : y*z < x*(y+z)) : 0 < coord x y z := by
  unfold coord
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))

theorem coord_mono (hx : 0 < x) (hz : 0 < z) (xy : x ≤ y) :
    coord x y z ≤ coord y x z := by
  have hy := hx.trans_le xy
  unfold coord
  rw [show y*x+y*z+x*z = x*y+x*z+y*z by ring]
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem coord_aux (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    curve x y z * (1 - coord y x z) * (1 - coord z x y) = x := by
  unfold curve coord
  rw [show y*x+y*z+x*z = x*y+x*z+y*z by ring, show z*x+z*y+x*y=x*y+x*z+y*z by ring]
  field_simp
  ring

/-- Contact at a strict shape. The last identity is the exact log slack over
the largest flattening used in Theorem 4.1. -/
theorem strict_shape (hx : 0 < x) (xy : x ≤ y) (xz : x ≤ z)
    (strict : y*z < x*(y+z)) :
    ∃ h : Arms, h.t ≤ h.u ∧ h.t ≤ h.v ∧
      h.X * (y+z) + h.Y * (x+z) + h.Z * (x+y) = curve x y z ∧
      curve x y z - (y+z) = h.t^2 * curve x y z := by
  have hy := hx.trans_le xy
  have hz := hx.trans_le xz
  have ht := coord_pos hx hy hz strict
  have tu := coord_mono hx hz xy
  have tv : coord x y z ≤ coord z x y := by
    simpa only [show coord x z y = coord x y z by
      unfold coord; rw [show x*z+x*y+z*y = x*y+x*z+y*z by ring, show 2*z*y=2*y*z by ring]]
      using coord_mono hx hy xz
  obtain ⟨h, T, U, V⟩ := realize ht (ht.trans_le tu) (ht.trans_le tv) (coord_sum hx hy hz)
  refine ⟨h, by rwa [T,U], by rwa [T,V], ?_, ?_⟩
  · have H := h.center
    unfold score at H
    rw [T,U,V] at H
    have E := coord_dim hy hx hz
    have F := coord_dim hz hx hy
    rw [show curve y x z = curve x y z by unfold curve; ring] at E
    rw [show curve z x y = curve x y z by unfold curve; ring] at F
    rw [← coord_dim hx hy hz, ← E, ← F]
    linear_combination curve x y z * H
  · rw [T]
    linarith only [coord_dim hx hy hz]

theorem inverse_shape (sum : t+u+v = 1) (w : ℝ) :
    w * (1-t) * (1-v) + w * (1-t) * (1-u) = w * (1-t^2) := by
  linear_combination -w * (1-t) * sum

/-- Dimension in the example with all log sides equal. -/
theorem square_curve (hx : 0 < x) : curve x x x = (9/4)*x := by
  unfold curve
  field_simp
  ring

def symmetric : Arms :=
  ⟨3/8,3/8,3/8,by norm_num,by norm_num,by norm_num,by norm_num [G,harmonic]⟩

theorem symmetric_A : symmetric.A = 1/8 := by norm_num [Arms.A,symmetric,harmonic]

theorem symmetric_t : symmetric.t = 1/3 := by
  unfold Arms.t
  rw [symmetric_A]
  norm_num [symmetric]

end BorderRank.Tripod
