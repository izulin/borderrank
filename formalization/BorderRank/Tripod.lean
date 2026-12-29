import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized tripods in §2 and Appendix A

This file treats the radial price as an explicit function of three real distances.
The spectral interpretation of this function is separate from the calculations here.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod

/-- The harmonic correction in the radial price. -/
def harmonic (x y z : ℝ) : ℝ := 1 / (1/x + 1/y + 1/z)

/-- Log price of a bit shared between sites at three distances from the center. -/
def G (x y z : ℝ) : ℝ := x + y + z - harmonic x y z

/-- Log price of the three leg dimensions at the point with coordinates x,y,z. -/
def score (x y z i j k : ℝ) : ℝ :=
  x * (1-i^2) + y * (1-j^2) + z * (1-k^2)

variable {x y z i j k w : ℝ}

theorem harmonic_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < harmonic x y z := by
  unfold harmonic
  positivity

theorem normalized (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    harmonic x y z / x + harmonic x y z / y + harmonic x y z / z = 1 := by
  let d := 1/x + 1/y + 1/z
  have hd : 0 < d := by unfold d; positivity
  change (1/d)/x + (1/d)/y + (1/d)/z = 1
  calc
    _ = d / d := by
      rw [show d / d = (1/x + 1/y + 1/z)/d from rfl]
      ring
    _ = 1 := div_self hd.ne'

/-- Completion of the square, with no sign condition on the trial vector. -/
theorem price_square (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (sum : i + j + k = 1) :
    G x y z - score x y z i j k =
      x * (i - harmonic x y z / x)^2 +
      y * (j - harmonic x y z / y)^2 +
      z * (k - harmonic x y z / z)^2 := by
  have h := normalized hx hy hz
  unfold G score
  generalize harmonic x y z = A at h ⊢
  calc
    _ = x * (i - A / x)^2 + y * (j - A / y)^2 + z * (k - A / z)^2
          + A * (2 * (i + j + k - 1) - (A / x + A / y + A / z - 1)) := by
            field_simp
            ring
    _ = _ := by rw [sum, h]; ring

theorem score_le (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (sum : i + j + k = 1) :
    score x y z i j k ≤ G x y z := by
  apply sub_nonneg.mp
  rw [price_square hx hy hz sum]
  positivity

/-- Tip lengths and the normalization of the shared label. -/
structure Arms where
  X : ℝ
  Y : ℝ
  Z : ℝ
  Xpos : 0 < X
  Ypos : 0 < Y
  Zpos : 0 < Z
  unit : G X Y Z = 1

namespace Arms

variable (h : Arms)

def A := harmonic h.X h.Y h.Z
def t := h.A / h.X
def u := h.A / h.Y
def v := h.A / h.Z
def sigma := h.X * h.t^2 * (1-h.t)
def q := h.X * (1-h.t^2)

theorem Apos : 0 < h.A := harmonic_pos h.Xpos h.Ypos h.Zpos
theorem tpos : 0 < h.t := div_pos h.Apos h.Xpos
theorem upos : 0 < h.u := div_pos h.Apos h.Ypos
theorem vpos : 0 < h.v := div_pos h.Apos h.Zpos

theorem sum : h.t + h.u + h.v = 1 := normalized h.Xpos h.Ypos h.Zpos
theorem tlt : h.t < 1 := by linarith [h.sum, h.upos, h.vpos]
theorem ult : h.u < 1 := by linarith [h.sum, h.tpos, h.vpos]
theorem vlt : h.v < 1 := by linarith [h.sum, h.tpos, h.upos]

theorem tX : h.t * h.X = h.A := div_mul_cancel₀ _ h.Xpos.ne'
theorem uY : h.u * h.Y = h.A := div_mul_cancel₀ _ h.Ypos.ne'
theorem vZ : h.v * h.Z = h.A := div_mul_cancel₀ _ h.Zpos.ne'

theorem length : h.X + h.Y + h.Z = 1 + h.A := by
  have hu := h.unit
  unfold G at hu
  unfold A
  linarith

theorem center : score h.X h.Y h.Z h.t h.u h.v = 1 := by
  have eq := price_square h.Xpos h.Ypos h.Zpos h.sum
  rw [h.unit] at eq
  change 1 - _ = h.X * (h.t - h.t)^2 + h.Y * (h.u - h.u)^2 +
    h.Z * (h.v - h.v)^2 at eq
  simp at eq
  linarith

theorem length_le : h.X + h.Y + h.Z ≤ 9 / 8 := by
  have h0 := score_le h.Xpos h.Ypos h.Zpos
    (show (1:ℝ)/3 + 1/3 + 1/3 = 1 by norm_num)
  rw [h.unit] at h0
  unfold score at h0
  linarith

theorem A_le : h.A ≤ 1 / 8 := by linarith [h.length, h.length_le]

theorem X_lt : h.X < 1 := by
  have e : h.A < h.Y := (div_lt_one h.Ypos).mp h.ult
  linarith [h.length, h.Zpos]

theorem A_le_t : h.A ≤ h.t := by
  calc
    h.A = h.t * h.X := h.tX.symm
    _ ≤ h.t := mul_le_of_le_one_right h.tpos.le h.X_lt.le

theorem sigma_eq : h.sigma = h.A * h.t * (1-h.t) := by
  unfold sigma
  rw [← h.tX]
  ring

theorem sigma_pos : 0 < h.sigma := by
  rw [h.sigma_eq]
  exact mul_pos (mul_pos h.Apos h.tpos) (sub_pos.mpr h.tlt)

theorem t_le_third (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    h.t ≤ 1/3 := by linarith [h.sum]

theorem X_ge (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    3/8 ≤ h.X := by
  have yt : h.Y ≤ h.X := by
    apply le_of_mul_le_mul_left _ h.tpos
    rw [h.tX, ← h.uY]
    exact mul_le_mul_of_nonneg_right hu h.Ypos.le
  have zt : h.Z ≤ h.X := by
    apply le_of_mul_le_mul_left _ h.tpos
    rw [h.tX, ← h.vZ]
    exact mul_le_mul_of_nonneg_right hv h.Zpos.le
  have s := h.center
  unfold score at s
  have y := mul_le_mul_of_nonneg_right yt
    (show 0 ≤ 1-h.u^2 by nlinarith [h.upos, h.ult])
  have z := mul_le_mul_of_nonneg_right zt
    (show 0 ≤ 1-h.v^2 by nlinarith [h.vpos, h.vlt])
  have s2 : 1/3 ≤ h.t^2 + h.u^2 + h.v^2 := by
    nlinarith only [h.sum, sq_nonneg (h.t-1/3),sq_nonneg (h.u-1/3),sq_nonneg (h.v-1/3)]
  linarith only [s,y,z,mul_le_mul_of_nonneg_left s2 h.Xpos.le]

theorem t_le_three_A (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    h.t ≤ 3 * h.A := by
  have s := mul_le_mul_of_nonneg_left (h.X_ge hu hv) h.tpos.le
  rw [h.tX] at s
  linarith [h.Apos]

theorem sigma_lower (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    (2/3) * h.A * h.t ≤ h.sigma := by
  rw [h.sigma_eq]
  linarith only [mul_le_mul_of_nonneg_left (h.t_le_third hu hv)
    (mul_pos h.Apos h.tpos).le]

/-- The other two normalized coordinates retain their ratio. -/
def movedU (r : ℝ) := h.u * (1-r) / (1-h.t)
def movedV (r : ℝ) := h.v * (1-r) / (1-h.t)

theorem moved_sum (r : ℝ) : r + h.movedU r + h.movedV r = 1 := by
  have H := sub_pos.mpr h.tlt
  unfold movedU movedV
  field_simp
  linarith only [congrArg (fun a : ℝ => a * (1-r)) h.sum]

/-- Identity (loss) for the one-dimensional family used in the lower bound. -/
theorem loss (w r : ℝ) :
    w - w * score h.X h.Y h.Z r (h.movedU r) (h.movedV r) =
      w * h.X / (1-h.t) * (r-h.t)^2 := by
  have H := sub_pos.mpr h.tlt
  have p := price_square h.Xpos h.Ypos h.Zpos (h.moved_sum r)
  rw [h.unit] at p
  change 1 - _ = h.X * (r-h.t)^2 + h.Y * (h.movedU r - h.u)^2 +
    h.Z * (h.movedV r - h.v)^2 at p
  calc
    _ = w * (1 - score h.X h.Y h.Z r (h.movedU r) (h.movedV r)) := by ring
    _ = _ := by
      rw [p]
      unfold movedU movedV
      have Y : h.Y * h.u^2 = h.X * h.t * h.u := by
        calc
          _ = (h.u * h.Y) * h.u := by ring
          _ = _ := by rw [h.uY, mul_comm h.X, h.tX]
      have Z : h.Z * h.v^2 = h.X * h.t * h.v := by
        calc
          _ = (h.v * h.Z) * h.v := by ring
          _ = _ := by rw [h.vZ, mul_comm h.X, h.tX]
      have eq : h.X * (1-h.t) * h.t = h.Y * h.u^2 + h.Z * h.v^2 := by
        rw [Y, Z]
        linear_combination -h.X * h.t * h.sum
      field_simp
      linear_combination -w * (r-h.t)^2 * eq

/-- Radial-code identity. All affine terms cancel in a permutation of the inputs. -/
theorem radial_code (hx : 0 < x) (hy : 0 < y) :
    G (h.X*x) (h.Y*y) (h.Z*y) = h.q*x + (1-h.q)*y +
      h.sigma * (x-y)^2 / ((1-h.t)*x + h.t*y) := by
  have X := h.Xpos
  have Y := h.Ypos
  have Z := h.Zpos
  have t := h.tpos
  have H := sub_pos.mpr h.tlt
  have A := h.Apos
  have d : 0 < (1-h.t)*x + h.t*y := by positivity
  have e : harmonic (h.X*x) (h.Y*y) (h.Z*y) =
      h.A*x*y / ((1-h.t)*x + h.t*y) := by
    have R : 1/(h.X*x) + 1/(h.Y*y) + 1/(h.Z*y) =
        ((1-h.t)*x + h.t*y) / (h.A*x*y) := by
      have r0 : 1-h.t = h.u + h.v := by linarith [h.sum]
      rw [r0, show h.u = h.A/h.Y from rfl, show h.v = h.A/h.Z from rfl,
        show h.t = h.A/h.X from rfl]
      field_simp
      ring
    unfold harmonic
    rw [R]
    field_simp
  unfold G q sigma
  rw [e, add_assoc (h.X*x), show h.Y*y + h.Z*y = (1+h.A-h.X)*y by
    linear_combination y * h.length]
  field_simp
  rw [← h.tX]
  ring

end Arms
end BorderRank.Tripod
