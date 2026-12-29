import BorderRank.TripodRectDirections

/-! A shape on a compact set determines an admissible steering problem. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w : ℝ} {J M j r : ℕ}

structure AtShape (g : Direction) (h : Arms) (R a b c : ℝ) : Prop where
  sorted : Sorted R a b c
  low : 1 ≤ span R*g.c
  arm : g.z = Walk.z h
  dir : g.z = Stop.mass (axes a b c)
  cheap : h.t ≤ h.u
  cheap' : h.t ≤ h.v

theorem Sorted.params (p : Sorted R a b c) : ∃ g h, AtShape g h R a b c := by
  obtain ⟨h,e,_⟩ := axes_contact p.interior
  let g : Direction := ⟨Walk.z h,1/span R,one_div_pos.mpr
    (zero_lt_one.trans_le (p.bound.trans (span_ge p.bound))),by rw [e]; exact p.mass_low,
    fun i => by unfold Walk.z;linarith [Walk.rho_pos h i],
    by rw [Fin.sum_univ_three]; exact Walk.z_sum h⟩
  have h₁ : 1 ≤ span R*g.c := by
    change 1 ≤ span R*(1/span R)
    rw [mul_one_div,div_self (by linarith [span_ge p.bound,p.bound] : span R ≠ 0)]
  have h₂ := (axes_pos p.pos.1 p.pos.2.1 p.pos.2.2).total
  have low (j : Fin 3) : Walk.z h j ≤ Walk.z h 0 := by
    rw [e]
    unfold Stop.mass
    apply div_le_div_of_nonneg_right _ h₂.le
    fin_cases j <;> norm_num [Stop.pairs,axes,Fin.reduceAdd] <;>
      linarith only [mul_le_mul_of_nonneg_right p.left p.pos.2.1.le,
        mul_le_mul_of_nonneg_right p.right p.pos.1.le]
  have u := low 1
  have v := low 2
  norm_num [Walk.z,Walk.rho] at u v
  exact ⟨g,h,p,h₁,rfl,e,by linarith,by linarith⟩

namespace AtShape
variable (p : AtShape g h R a b c)
include p

theorem x_eq (j : ℕ) :
    rayAt g (speed a b c) j = (log 2 * j) • axes a b c := by
  have x := p.sorted.pos
  have u := axes_pos x.1 x.2.1 x.2.2
  funext i
  have e := u.log_side i
  rw [axes_price] at e
  simp only [rayAt,speed,p.dir,Pi.smul_apply,smul_eq_mul]
  linear_combination log 2 * j * e

theorem slack_eq : surplus a b c = curve a b c*h.t^2 := by
  have x := p.sorted.pos
  have u := (axes_pos x.1 x.2.1 x.2.2).log_dim 0
  rw [axes_price,← p.dir,p.arm] at u
  norm_num [Walk.z,Walk.rho,Stop.legs,axes] at u
  rw [surplus,p.sorted.maxeq]
  linarith only [u]

theorem lower : h.A^2 ≤ R * surplus a b c := by
  rw [p.slack_eq,← mul_assoc]
  have u := pow_le_pow_left₀ h.Apos.le h.A_le_t 2
  exact u.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith [p.sorted.omega_low]))

theorem upper : surplus a b c ≤ 27*R*h.A^2 := by
  rw [p.slack_eq]
  have u := pow_le_pow_left₀ h.tpos.le (h.t_le_three_A p.cheap p.cheap') 2
  linarith only [mul_le_mul p.sorted.omega_hi u (sq_nonneg _) (by linarith [p.sorted.bound])]

end AtShape

theorem log_stretch (hr : 1 ≤ R) {x : ℝ} (hx : 0 ≤ x) :
    log (1+R*x) ≤ R*log (1+x) := by
  have hr' : 0 < R := by linarith
  have he := log_le_sub_one_of_pos
    (show 0 < (1+R*x)/(1+x) by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  have hl := log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [log_inv] at hl
  have hu : (1+R*x)/(1+x)-1 = (R-1)*(1-(1+x)⁻¹) := by field_simp; ring
  rw [hu] at he
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr)]

theorem AtShape.compare (p : AtShape g h R a b c) (M : ℕ) :
    ray 1 (1/h.A) M ≤ 27*R^2 * ray (surplus a b c) 1 M := by
  have hp := h.Apos
  have hr := p.sorted.bound
  have ps := p.sorted.positive
  have h₁ : log (1+h.A^2*M) ≤ R * log (1+surplus a b c*M) := by
    apply le_trans _ (log_stretch hr (show 0 ≤ surplus a b c*M by positivity))
    apply log_le_log (by positivity)
    linarith only [mul_le_mul_of_nonneg_right p.lower (Nat.cast_nonneg (α:=ℝ) M)]
  rw [ray,ray,one_pow,div_one,one_mul,div_one,one_div,inv_pow,div_inv_eq_mul,
    mul_comm (M:ℝ)]
  have hl : 0 ≤ log (1+surplus a b c*M) := log_nonneg (le_add_of_nonneg_right (by positivity))
  field_simp
  rw [mul_comm (M:ℝ) (surplus a b c)]
  linarith only [mul_le_mul_of_nonneg_left h₁ ps.le,
    mul_le_mul_of_nonneg_right p.upper (show 0 ≤ R*log (1+surplus a b c*M)
      from mul_nonneg (by linarith) hl)]

end BorderRank.Tripod.Capped.Rect
