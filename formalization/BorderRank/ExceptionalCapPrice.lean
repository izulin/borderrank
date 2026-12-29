import BorderRank.ExceptionalCapErrors

/-! The concave correction for positive price credit. -/
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {k : ℕ} {H : Arms} {γ : ℝ} {x : Position} {μ : Steering.Law Position}
  {u : Mix ℕ}

def capPrice (k : ℕ) (Z : ℝ) := Z - (16/poly k^2)*(max Z 0)^2

theorem cap_increment (Z V : ℝ) (k : ℕ) :
    capPrice k Z + V - (32/poly k^2*max Z 0)*V - 16/poly k^2 * V^2 ≤ capPrice k (Z+V) := by
  have h : (max (Z+V) 0)^2 ≤ (max Z 0 + V)^2 := by
    rw [← sq_abs (max Z 0 + V)]
    apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    exact max_le ((add_le_add (le_max_left _ _) le_rfl).trans (le_abs_self _)) (abs_nonneg _)
  unfold capPrice
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ 16/poly k^2 by positivity)
  rw [show 32/poly k^2 = 2*(16/poly k^2) by ring]
  linarith only [t]

theorem cap_loss {p h r ε : ℝ} (hp : 1 ≤ p) (hh : p^3 ≤ h) (hv : 0 ≤ r)
    (he : 0 ≤ ε) (small : p*h*r ≤ 1) :
    5*(p*(r+ε)) + 16/p^2*(100*h*r + p*(r+h^2*r^2+ε)) ≤
      6000*h/p^2*r + 100*p*ε := by
  have h₁ : 0 < p := zero_lt_one.trans_le hp
  have h₂ := (pow_pos h₁ 3).le.trans hh
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hv,mul_le_mul_of_nonneg_right
    (le_self_pow₀ hp (show 3 ≠ 0 by decide)) hv,mul_le_mul_of_nonneg_right small
    (mul_nonneg h₂ hv),mul_le_mul_of_nonneg_right (le_self_pow₀ hp (show 3 ≠ 0 by decide))
    he,mul_nonneg h₁.le he,mul_nonneg h₁.le hv]

theorem Active.cap_price (f : Active k u) (g : Large k) (ha : 0 ≤ direction γ)
    (hb : direction γ ≤ 1) (est : Estimates k H γ (velocity u k (atPoint H x)) x μ)
    (Z : ℝ) (hZ : Z ≤ poly k^2/8) :
    capPrice k Z - span k/2*energy (direction γ) (velocity u k (atPoint H x))
      - 10^8*span k/poly k*ratio u k (atPoint H x) - exp (-(5*poly k)) ≤
        μ.expect (fun y => capPrice k (Z + cash (Walk.z H) (span k) x y)) := by
  let X := atPoint H x
  let v := velocity u k X
  let V := cash (Walk.z H) (span k) x
  let A := span k/2*energy (direction γ) v
  let D := poly k*(‖v‖^2+eps k)
  let t := 32/poly k^2*max Z 0
  have hp := poly_pos k
  have hs := span_pos k
  have he := eps_pos k
  have h₁ : 0 ≤ t := mul_nonneg (by positivity) (le_max_right _ _)
  have h₂ : t ≤ 4 := by
    have hz := max_le hZ (show 0 ≤ poly k^2/8 by positivity)
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hz]
  have hA : 0 ≤ A := by
    unfold A energy
    have := sub_nonneg.mpr hb
    positivity
  have hD : 0 ≤ D := by unfold D;positivity
  have mn : |μ.expect V+A| ≤ D := est.price
  have m₁ : t*μ.expect V ≤ 4*D := by
    apply (mul_le_mul_of_nonneg_left
      (by linarith only [abs_le.mp mn,hA] : μ.expect V ≤ D) h₁).trans
    exact mul_le_mul_of_nonneg_right h₂ hD
  have lo : capPrice k Z + μ.expect V - t*μ.expect V -
      16/poly k^2*μ.expect (fun y => V y^2) ≤ μ.expect (fun y => capPrice k (Z+V y)) := by
    have e := μ.mono (fun y => cap_increment Z (V y) k)
    rw [Steering.Law.expect_sub,Steering.Law.expect_sub,Steering.Law.expect_add,
      Steering.Law.expect_const,Steering.Law.expect_mul,Steering.Law.expect_mul] at e
    exact e
  have ms := mul_le_mul_of_nonneg_left est.square (show 0 ≤ 16/poly k^2 by positivity)
  have ml := cap_loss (poly_ge k) ((pmono k (show 3 ≤ 20 by decide)).trans (span_low k))
    (sq_nonneg ‖v‖) he.le (f.speed_square g X)
  have loss := f.price_errors g X
  dsimp only [D,A,V,v,X] at lo ms ml loss mn m₁
  linarith only [lo,ms,ml,loss,abs_le.mp mn,m₁]

end BorderRank.Exceptional.Line
