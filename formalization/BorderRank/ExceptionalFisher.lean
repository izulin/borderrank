import BorderRank.ExceptionalField

/-! # Smoothing inequalities for the cost of control -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {f g : Fn}

theorem H_sub (ht : 0 < t) (p : Pt) (a : Nice f) (b : Nice g) :
    H t p (fun x => f x-g x) = H t p f - H t p g := by
  simp only [H,mul_sub,integral_sub (a.int ht p) (b.int ht p)]

theorem test {F : ℝ} (h : 0 < F) (v x : ℝ) :
    2*x*v-x^2*F ≤ v^2/F := by
  rw [le_div_iff₀ h]
  linarith only [sq_nonneg (v-x*F)]

theorem optimize {F : ℝ} (h : 0 < F) (v : ℝ) :
    v^2/F = 2*(v/F)*v-(v/F)^2*F := by field_simp;ring

namespace Mix
variable (u : Mix I)

theorem J_nonneg (ht : 0 ≤ t) (b : Bool) (p : Pt) : 0 ≤ u.fish t b p :=
  div_nonneg (sq_nonneg _) (u.positive ht p).le
theorem rate_nonneg (ht : 0 ≤ t) (p : Pt) : 0 ≤ u.rate t p :=
  sum_nonneg fun i hi => mul_nonneg (div_pos u.large (u.time i hi)).le
    (G_pos (u.posT ht hi) ..).le

theorem J_eq (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    u.fish t b p = u.raw t p*(u.speed t b p)^2 := by
  have h := u.positive ht p
  unfold fish J speed; field_simp

theorem J_smooth (hs : 0 < s) (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    u.fish (s+t) b p ≤ H s p (u.fish t b) := by
  let a := u.speed (s+t) b p
  have b₁ := (Nice.const (2*a)).times (u.nice1 ht b)
  have b₂ := (Nice.const (a^2)).times (u.nice ht)
  have le := H_mono hs p (b₁.sub b₂) (u.niceJ ht b)
    (fun x => test (u.positive ht x) (u.slope t b x) a)
  rw [H_sub hs p b₁ b₂,H_smul,H_smul,u.smooth hs ht,u.smooth1 hs ht] at le
  exact (optimize (u.positive (add_nonneg hs.le ht) p) _).le.trans le

theorem J_mixed (ht : 0 ≤ t) (b : Bool) (p : Pt) : u.fish t b p ≤
    ∑ i ∈ u.S, u.B*(drift b (t+u.τ i) (u.m i) p)^2*G (t+u.τ i) (u.m i) p := by
  let a := u.speed t b p
  apply le_trans (optimize (u.positive ht p) _).le
  change 2*a*u.slope t b p-a^2*u.raw t p ≤ _
  rw [raw,slope,mul_add,mul_sum,mul_sum]
  apply le_trans (sub_le_sub_left (le_add_of_nonneg_left
    (mul_nonneg (sq_nonneg _) u.pos.le)) _)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  unfold G1
  linarith only [mul_nonneg (sq_nonneg (a-drift b (t+u.τ i) (u.m i) p))
    (mul_pos u.large (G_pos (u.posT ht hi) (u.m i) p)).le]

theorem J_top (b : Bool) (p : Pt) :
    u.fish 0 b p ≤ u.curve 0 b p + u.rate 0 p := by
  apply (u.J_mixed le_rfl b p).trans
  rw [curve,rate,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold G2
  rw [zero_add]
  exact le_of_eq (by ring)

theorem J_vertical (hs : 0 < s) (p : Pt) (hp : p.2 = 0) :
    H s p (u.fish 0 false) ≤ u.rate s p := by
  apply le_trans (H_mono hs p (u.niceJ le_rfl false)
    ((u.nice2 le_rfl false).plus (u.nice_rate le_rfl)) (u.J_top false))
  rw [H_add hs p (u.nice2 le_rfl false) (u.nice_rate le_rfl),
    u.smooth2 hs le_rfl,u.smooth_rate hs le_rfl,add_zero]
  apply add_le_of_nonpos_left
  apply sum_nonpos
  intro i hi
  have h := u.posT hs.le hi
  have e : drift false (s+u.τ i) (u.m i) p = 0 := by simp [drift,dx,X,u.axis i hi,hp]
  rw [G2,e,zero_pow (by decide),zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos u.large.le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (G_pos h ..).le)

end Mix
end BorderRank.Exceptional.Gauss
