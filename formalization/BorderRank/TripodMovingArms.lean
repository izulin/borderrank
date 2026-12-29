import BorderRank.TripodMovingBase

/-! # Opening the two short arms
The cost of narrowing the middle dimension is controlled by the
product of the two-arm sum with the shorter logarithmic side. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod.Moving
open Real
universe u
variable {K : Type u} [Field K] {h : Arms} {x y z w : ℝ}

structure Tuned (h : Arms) (x y w : ℝ) : Prop where
  tiny : h.t ≤ e
  budget : w*h.t^2 = gap
  ratioU : h.movedU 0 = x/w
  ratioV : h.movedV 0 = y/w
  width : (h.Y+h.Z)*y ≤ 4*e*√w
  short : h.Y+h.Z ≤ 4*e

theorem tune (ew : w = x+y) (hw : 1 ≤ w) (hy : √w ≤ y) (hx : y ≤ x) :
    ∃ h : Arms, Tuned h x y w := by
  have pw : 0 < w := by linarith
  have ps : 0 < √w := by positivity
  have py : 0 < y := ps.trans_le hy
  have px : 0 < x := py.trans_le hx
  have pe := e_pos
  let t := e/√w
  have pt : 0 < t := by unfold t;positivity
  have te : t ≤ e := div_le_self pe.le (Real.one_le_sqrt.mpr hw)
  have lo : 1/2 ≤ 1-t := by unfold e at te;linarith
  have po : 0 < 1-t := by linarith
  have su : t + ((1-t)*x/w) + ((1-t)*y/w) = 1 := by
    field_simp
    linear_combination (t-1)*ew
  obtain ⟨h,ht,hu,hv⟩ := realize pt (by positivity) (by positivity) su
  have est (Y a : ℝ) (hY : 0 < Y) (hya : y ≤ a)
      (h₁ : (1-t)*a/w*Y = h.A) : Y*y ≤ 2*e*√w := by
    have h₂ : (1-t)*a*Y ≤ w*t := by
      rw [div_mul_eq_mul_div] at h₁
      rw [(div_eq_iff pw.ne').mp h₁,mul_comm w]
      exact mul_le_mul_of_nonneg_right (ht ▸ h.A_le_t) pw.le
    have h₃ : w*t = e*√w := by unfold t;field_simp;rw [sq_sqrt pw.le]
    rw [h₃] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right (mul_le_mul lo hya py.le po.le) hY.le]
  have hw' : (h.Y+h.Z)*y ≤ 4*e*√w := by
    linarith only [est h.Y x h.Ypos hx (hu ▸ h.uY),est h.Z y h.Zpos le_rfl (hv ▸ h.vZ)]
  refine ⟨h,ht ▸ te,?_,?_,?_,hw',?_⟩
  · rw [ht]
    unfold t
    rw [div_pow,sq_sqrt pw.le,e_sq]
    field_simp
  · rw [Arms.movedU,hu,ht]
    field_simp
    ring
  · rw [Arms.movedV,hv,ht]
    field_simp
    ring
  · exact le_of_mul_le_mul_right
      (hw'.trans (mul_le_mul_of_nonneg_left hy (by positivity))) py

namespace Tuned
variable (p : Tuned h x y w)
include p

theorem main : 1-4*e ≤ h.X := by linarith only [p.short,h.length,h.Apos]

theorem factor : h.X/(1-h.t) ≤ 1.000001 := by
  rw [div_le_iff₀ (sub_pos.mpr h.tlt)]
  have ht := p.tiny
  unfold e at ht
  linarith only [h.X_lt,ht]

theorem price_at_threshold (ew : w = x+y) (pw : 0 < w) :
    h.X*w+h.Y*(y+x*y/w)+h.Z*(x+x*y/w) =
      w - h.X/(1-h.t)*gap := by
  have hl := h.loss w 0
  rw [p.ratioU,p.ratioV,score] at hl
  have h₁ : w*(1-(x/w)^2) = y+x*y/w := by
    field_simp
    linear_combination (w+x)*ew
  have h₂ : w*(1-(y/w)^2) = x+x*y/w := by
    field_simp
    linear_combination (w+y)*ew
  rw [← p.budget]
  linear_combination - h.Y*h₁ - h.Z*h₂ - hl

theorem price_bounds (ew : w = x+y) (hw : 1 ≤ w)
    (hz : x*y/w - gap*y/√w ≤ z) (hz' : z ≤ x*y/w) :
    w - 1.01*gap ≤ h.X*w+h.Y*(y+z)+h.Z*(x+z) ∧
    h.X*w+h.Y*(y+z)+h.Z*(x+z) ≤ w := by
  have pw : 0 < w := by linarith
  have ps : 0 < √w := by positivity
  have h₁ := p.price_at_threshold ew pw
  have hd := gap_pos
  have h₂ : (h.Y+h.Z)*(gap*y/√w) ≤ 4*e*gap := by
    rw [← mul_div_assoc,div_le_iff₀ ps]
    linarith only [mul_le_mul_of_nonneg_right p.width hd.le]
  have h₃ := add_pos h.Ypos h.Zpos
  constructor
  · have h₄ : 4*e*gap ≤ 0.001*gap := by norm_num [e,gap]
    linarith only [h₁,h₂,h₄,hd,mul_le_mul_of_nonneg_left hz h₃.le,
      mul_le_mul_of_nonneg_right p.factor hd.le]
  · linarith only [h₁,mul_le_mul_of_nonneg_left hz' h₃.le,
      mul_pos (div_pos h.Xpos (sub_pos.mpr h.tlt)) hd]

/-- The marked positions pay only for the curvature of the radial price. -/
theorem marked (hw : 1 ≤ w) {r : ℝ} (hr : w ≤ r) :
    G (h.X*(1/16000)) h.Y h.Z * r -
      r + (1-1/16000)*h.X*w ≤ 16001*gap := by
  have pw : 0 < w := by linarith
  have ha := h.tpos
  have h₀ := sub_pos.mpr h.tlt
  let a : ℝ := 1/16000
  have pa : 0 < a := by norm_num [a]
  have he : 0 < (1-h.t)*a+h.t := by positivity
  have h₂ : h.sigma*(a-1)^2 / ((1-h.t)*a+h.t) ≤ 16000*h.X*h.t^2 := by
    rw [div_le_iff₀ he,Arms.sigma]
    unfold a
    have hp := h.Xpos
    linarith only [mul_pos (mul_pos hp (pow_pos ha 2)) h₀,
      mul_pos (mul_pos hp (pow_pos ha 2)) ha]
  have h₃ : G (h.X*a) h.Y h.Z - 1 + (1-a)*h.X ≤ 16001*h.t^2 := by
    have hu := h.radial_code pa zero_lt_one
    simp only [mul_one] at hu
    unfold Arms.q at hu
    unfold a at *
    linarith only [hu,h₂,mul_le_mul_of_nonneg_right h.X_lt.le (sq_nonneg h.t),
      mul_pos h.Xpos (pow_pos ha 2)]
  have he' : G (h.X*a) h.Y h.Z ≤ 1 := by
    have h₄ : h.t^2 ≤ e^2 := pow_le_pow_left₀ ha.le p.tiny 2
    have h₅ := p.main
    unfold a at h₃ ⊢
    unfold e at h₄ h₅
    linarith only [h₃,h₄,h₅]
  change G (h.X*a) h.Y h.Z*r - r + (1-a)*h.X*w ≤ 16001*gap
  linarith only [mul_le_mul_of_nonneg_right h₃ pw.le,
    mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hr),p.budget]

end Tuned
end BorderRank.Tripod.Moving
