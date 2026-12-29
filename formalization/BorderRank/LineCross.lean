import BorderRank.ExceptionalSpeed

/-! The smoothing scale forces uniformly small velocity. The covariance
error is thus controlled by the square root of a phase length. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ}

variable {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {γ : ℝ}

theorem Active.speed_cap (f : Active k u) (h : Large k) (p : Pt) :
    ‖velocity u k p‖ ≤ 1/poly k^3000 := by
  have q := poly_pos k
  have v := u.positive (smooth_pos k).le p
  have e := f.rate_bound (smooth_pos k).le p
  have d := dust_floor h
  have b := u.floor (smooth_pos k).le p
  rw [f.base] at b
  apply le_of_sq_le_sq _ (by positivity)
  apply (f.speed h p).trans
  unfold ratio
  rw [← mul_div_assoc,← add_div,div_le_iff₀ v]
  apply le_of_mul_le_mul_right _ (smooth_pos k)
  have a : 1000*poly k+1 ≤ (1/poly k^3000)^2*smooth k := by
    rw [smooth,div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      add_mul,one_mul,mul_assoc,← pow_succ']
    rw [show 3000*2+1=(6001:ℕ) by rfl,show 3000*2=(6000:ℕ) by rfl]
    linarith only [pmul h.big (by norm_num : (1001:ℝ) ≤ 10^40) (by decide : 6001 < 6400),
      pmono k (by decide : 6000 ≤ 6001)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 1000*poly k by positivity),
    d,b,mul_le_mul_of_nonneg_right a v.le]

theorem span_sq (h : Large k) : span k^2 ≤ poly k^60 := by
  rw [show 60=30*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ (span_pos _).le h.span_high _

theorem cross_bound (h : Large k) (f : Active k u)
    (est : Estimates k H γ (velocity u k (atPoint H x)) x μ) (i j : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x) (atPoint H y)) -
      (if i=j then span k else 0)| ≤ 4*poly k^12 := by
  have p := poly_pos k
  have a : √(span k) ≤ 2*poly k^11 := by
    rw [sqrt_le_iff,span,halvings_cast,mul_pow,← pow_mul]
    refine ⟨by positivity,?_⟩
    linarith only [pmono k (by decide : 21 ≤ 11*2),pow_pos p 21,
      mul_le_mul_of_nonneg_left Clock.logtwo.2 (pow_pos p 21).le]
  have b : span k^2*‖velocity u k (atPoint H x)‖ ≤ 1 := by
    apply (mul_le_mul (span_sq h) (f.speed_cap h _) (norm_nonneg _) (by positivity)).trans
    rw [mul_one_div,div_le_one (by positivity)]
    exact pmono _ (by decide)
  have c : span k^2*eps k ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((span_sq h).trans (h.main_ge (by decide))) (eps_pos k).le).trans
      (by simpa using h.eps_le (by decide : 1 ≤ 49))
  apply (est.cross i j).trans
  have d : √(span k)+span k^2*‖velocity u k (atPoint H x)‖+span k^2*eps k ≤ 4*poly k^11 :=
    by linarith only [a,b,c,one_le_pow₀ (n:=11) (poly_ge k)]
  exact (mul_le_mul_of_nonneg_left d p.le).trans_eq (by ring)

theorem enough (h : Large k) : 10000*poly k^14 ≤ span k/poly k^6 := by
  rw [le_div_iff₀ (pow_pos (poly_pos k) _),mul_assoc,← pow_add,span,halvings_cast]
  linarith only [pmul h.big (by norm_num : (10000:ℝ) ≤ 10^40) (by decide : 14+6 < 21),
    mul_le_mul_of_nonneg_left Clock.logtwo.1 (pow_pos (poly_pos k) 21).le]

end BorderRank.Exceptional.Line
