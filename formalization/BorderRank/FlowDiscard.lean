import BorderRank.FlowCompare
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset
namespace Family

variable {f g : Family} {r t : ℝ}
theorem low (f : Family) (n : ℕ) (hr : 0 ≤ r) : 0 ≤ Wave.at0 r (f.source n) := by
  induction n with
  | zero => simp [source]
  | succ n ih =>
    rw [step]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (f.total hr)) ih)

theorem high (f : Family) (n : ℕ) (hr : 0 ≤ r) :
    Wave.at0 r (f.source n) ≤ f.M 2 r := by
  simpa [fac] using (le_abs_self _).trans (f.derivative n 0 hr)

theorem one_more (n : ℕ) {w x : ℝ} (hr : 0 ≤ r)
    (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h₀ : f.M 0 r = g.M 0 r+w)
    (h₁ : f.M 1 r = g.M 1 r+w*x)
    (e₁ : g.M 1 r ≤ x*g.M 0 r) (e₂ : g.M 2 r ≤ x*g.M 1 r) :
    |Wave.at0 r (f.source n) - Wave.at0 r (g.source n)| ≤ 2*w*x^2 := by
  induction n with
  | zero => simp [source]; positivity
  | succ n ih =>
    rw [step,step]
    have eq : f.M 1 r^2+(1-f.M 0 r)*Wave.at0 r (f.source n) -
        (g.M 1 r^2+(1-g.M 0 r)*Wave.at0 r (g.source n)) =
        (1-f.M 0 r)*(Wave.at0 r (f.source n)-Wave.at0 r (g.source n)) +
          w*(2*x*g.M 1 r+w*x^2-Wave.at0 r (g.source n)) := by
      rw [h₁,h₀];ring
    rw [eq]
    have hp := g.nonneg 1 r
    have u := mul_nonneg hx hp
    have y := mul_nonneg hw (sq_nonneg x)
    have k : |2*x*g.M 1 r+w*x^2-Wave.at0 r (g.source n)| ≤ 2*x^2*f.M 0 r := by
      rw [abs_of_nonneg (by linarith only [u,y,g.high n hr,e₂]),h₀]
      linarith only [g.low n hr,y,mul_le_mul_of_nonneg_left e₁ hx]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr (f.total hr))]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (f.total hr)),
      mul_le_mul_of_nonneg_left k hw]

theorem extra (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (v : ℝ) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h₀ : ∀ r, 0 ≤ r → f.M 0 r = g.M 0 r + v*exp (-x*r))
    (h₁ : ∀ r, 0 ≤ r → f.M 1 r = g.M 1 r + v*exp (-x*r)*x)
    (e : ∀ j : ℕ, j ∈ g.I → g.x j ≤ x) :
    |f.solution n 0 t r - g.solution n 0 t r| ≤
      2*v*x^2*Wave.ray x 3 t r := by
  have bd (r : ℝ) (hr : 0 ≤ r) :
      |Wave.at0 r (f.source n) - Wave.at0 r (g.source n)| ≤ 2*v*x^2*exp (-x*r) := by
    rw [show 2*v*x^2*exp (-x*r) = 2*(v*exp (-x*r))*x^2 by ring]
    apply one_more _ hr (by positivity) hx (h₀ _ hr) (h₁ _ hr)
    · unfold M
      rw [mul_sum]
      exact sum_le_sum fun j hj => by
        rw [pow_one,pow_zero,mul_one,mul_comm x]
        exact mul_le_mul_of_nonneg_left (e j hj) (g.mp _ hj)
    unfold M
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [pow_one,pow_two,← mul_assoc,mul_comm x]
      exact mul_le_mul_of_nonneg_left (e j hj) (mul_nonneg (g.mp _ hj) (g.x0 _))
  let p := (Wave.atom x hx).scale (2*v*x^2)
  have a := ((f.source n).sub (g.source n)).mono p 3 ht hr (by
    intro r hr
    simpa [p] using (abs_le.mp (bd r hr)).2)
  have b := ((g.source n).sub (f.source n)).mono p 3 ht hr (by
    intro r hr
    simp only [p,Wave.at_sub,Wave.at_scale,Wave.at_atom]
    linarith only [(abs_le.mp (bd r hr)).1])
  rw [Wave.run_sub] at a b
  rw [abs_le]
  exact ⟨by rw [neg_le,neg_sub];exact b,a⟩
end Family
end BorderRank.Tripod.Capped.Rect.HeatFlow
