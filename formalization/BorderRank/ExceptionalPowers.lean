import BorderRank.ExceptionalTimetable

/-! # Common scale and mesh bounds for both stopping tests -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Filter Planar

variable {k i j : ℕ} {c U p : ℝ}

theorem poly_eventually (n : ℕ) : ∀ᶠ k : ℕ in atTop, poly k^n ≤ M k := by
  have u := (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [u.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with k hk
  change ((↑(k+1):ℝ)^n / (2:ℝ)^(k+1)) < 1/2 at hk
  rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) k,div_lt_iff₀ (by positivity)] at hk
  unfold poly M
  linarith

theorem radius_identity (k : ℕ) : poly k^4*radius k^2 = M k := by
  have h := M_pos k
  have p := poly_pos k
  rw [radius,div_pow,sq_sqrt h.le]
  field_simp

theorem radius_eventually (n : ℕ) : ∀ᶠ k : ℕ in atTop, poly k^n ≤ radius k := by
  filter_upwards [poly_eventually (4+n*2)] with k hk
  rw [pow_add,pow_mul,← radius_identity k] at hk
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hk (pow_pos (poly_pos _) _)) (radius_pos k).le

theorem pmono (k : ℕ) {i j : ℕ} (h : i ≤ j) : poly k^i ≤ poly k^j :=
  pow_le_pow_right₀ (poly_ge k) h

theorem pmono1 (k : ℕ) {j : ℕ} (h : j ≠ 0) : poly k ≤ poly k^j :=
  le_self_pow₀ (poly_ge k) h

theorem pmul (hp : 10^40 ≤ p) {w : ℝ} (hw : w ≤ 10^40)
    (h : i < j) : w*p^i ≤ p^j := by
  have hg : 1 ≤ p := by linarith
  rw [show p^j = p^j by rfl]
  apply (mul_le_mul_of_nonneg_right (hw.trans hp) (pow_nonneg (zero_le_one.trans hg) _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hg h

def halvings (k : ℕ) := 2*(k+1)^21
def span (k : ℕ) := (halvings k:ℝ)*log 2
def slots (k : ℕ) := (2^k)^50
def eps (k : ℕ) := (halvings k:ℝ)/slots k
def rounds (k : ℕ) := ⌈poly k^3*radius k^2/span k⌉₊

theorem halvings_cast (k : ℕ) : (halvings k : ℝ) = 2*poly k^21 := by
  rw [halvings,poly,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
theorem slots_cast (k : ℕ) : (slots k:ℝ) = (M k)^50 := by rw [slots,M,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
theorem halvings_min (k : ℕ) : 2 ≤ halvings k := by
  have hh : 1 ≤ (k+1)^21 := one_le_pow₀ (by omega)
  unfold halvings;omega

theorem span_low (k : ℕ) : poly k^20 ≤ span k := by
  rw [span,halvings_cast]
  linarith only [pmono k (show 20 ≤ (21:ℕ) by decide),
    mul_le_mul_of_nonneg_left Clock.logtwo.1 (pow_pos (poly_pos k) 21).le]

theorem span_one (k : ℕ) : 1 ≤ span k := (one_le_pow₀ (poly_ge k)).trans (span_low _)
theorem span_pos (k : ℕ) : 0 < span k := zero_lt_one.trans_le (span_one _)
theorem eps_pos (k : ℕ) : 0 < eps k := by
  have := M_pos k
  have := poly_pos k
  rw [eps,halvings_cast,slots_cast]
  positivity

structure Large (k : ℕ) : Prop where
  big : 10^40 ≤ poly k
  base : poly k^8000 ≤ radius k
  top : poly k^8000 ≤ M k

theorem large : ∀ᶠ k : ℕ in atTop, Large k := by
  filter_upwards [poly_large.eventually (eventually_ge_atTop (10^40)),radius_eventually 8000,
    poly_eventually 8000] with k a b d
  exact ⟨a,b,d⟩

namespace Large
variable (f : Large k)
include f

theorem radius_ge (h : i ≤ 8000) : poly k^i ≤ radius k := (pmono _ h).trans f.base
theorem main_ge (h : i ≤ 8000) : poly k^i ≤ M k := (pmono _ h).trans f.top
theorem radius_one : 1 ≤ radius k := (one_le_pow₀ (poly_ge _)).trans f.base
theorem p_le : poly k ≤ M k := (pmono1 _ (by decide)).trans f.top
theorem r_le : poly k ≤ radius k := (pmono1 _ (by decide)).trans f.base
theorem span_high : span k ≤ poly k^30 := by
  rw [span,halvings_cast]
  linarith only [pmul f.big (by norm_num : (2:ℝ) ≤ 10^40) (show 21 < (30:ℕ) by decide),
    mul_le_mul_of_nonneg_left Clock.logtwo.2 (pow_pos (poly_pos k) 21).le]

theorem eps_high : eps k * M k^49 ≤ 1 := by
  rw [eps,halvings_cast,slots_cast,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (M_pos _) _),one_mul]
  rw [pow_succ' (M k) 49]
  exact mul_le_mul_of_nonneg_right
    ((pmul f.big (by norm_num) (by decide : 21 < (8000:ℕ))).trans f.top)
    (pow_pos (M_pos _) _).le

theorem eps_le (h : i ≤ 49) : eps k * M k^i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (M_ge _) h) (eps_pos _).le).trans f.eps_high

theorem eps_small : eps k ≤ 1 := by simpa using f.eps_le (by decide : 0 ≤ 49)

theorem precise : poly k^4*span k*eps k ≤ 1 := by
  rw [mul_comm _ (eps k)]
  apply le_trans _ (f.eps_le (by decide : 1 ≤ 49))
  rw [pow_one]
  apply mul_le_mul_of_nonneg_left _ (eps_pos _).le
  apply (mul_le_mul_of_nonneg_left f.span_high (pow_pos (poly_pos _) _).le).trans
  rw [← pow_add]
  exact f.main_ge (by decide)

theorem rounds_bound : poly k^3*radius k^2 ≤ rounds k*span k ∧
    rounds k*span k ≤ 2*(poly k^3*radius k^2) := by
  have hr := radius_pos k
  have hp := poly_pos k
  have hs := span_pos k
  unfold rounds
  refine ⟨(div_le_iff₀ hs).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (show 0 ≤ poly k^3*radius k^2/span k by positivity)) hs
  rw [add_mul,one_mul,div_mul_cancel₀ _ hs.ne'] at h
  have h' : span k ≤ radius k^2 := (f.span_high.trans
    (f.radius_ge (by decide))).trans (le_self_pow₀ f.radius_one (by decide))
  linarith only [h,h',le_mul_of_one_le_left (sq_nonneg (radius k))
    (one_le_pow₀ (n:=3) (poly_ge k))]

theorem rounds_small : rounds k*span k ≤ M k/16 := by
  rw [← radius_identity k]
  linarith only [f.rounds_bound.2,mul_le_mul_of_nonneg_right f.big
    (show 0 ≤ poly k^3*radius k^2 by have := poly_pos k;positivity),
    show 0 ≤ poly k^3*radius k^2 by have := poly_pos k;positivity]

theorem rounds_le : (rounds k:ℝ) ≤ M k := by
  linarith only [f.rounds_small,le_mul_of_one_le_right
    (Nat.cast_nonneg (α:=ℝ) (rounds k)) (span_one k),M_pos k]

omit f in
theorem init_aux {n r : ℕ} {x : ℝ} (hr : (r:ℝ) ≤ exp x)
    (hi : (2:ℝ)^n ≤ exp x) (hx : 1 ≤ (2:ℝ)^n*r)
    (le : 2 ≤ exp x) (hp : 0 ≤ x) :
    (↑(2^n*r+1:ℕ):ℝ) ≤ exp (4*x) := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  apply le_trans (b:=2*((2:ℝ)^n*r)) (by linarith only [hx])
  apply (mul_le_mul le (mul_le_mul hi hr (Nat.cast_nonneg _) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hp]

theorem init_slots :
    (↑(2^(rounds k*halvings k)*slots k+1:ℕ):ℝ) ≤ exp (M k/4) := by
  have hs : (slots k:ℝ) ≤ exp (50*poly k) := by
    rw [slots_cast,← log_le_iff_le_exp (pow_pos (M_pos _) _),log_pow,M,log_pow]
    unfold poly
    rw [Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left Clock.logtwo.2
      (Nat.cast_nonneg (α:=ℝ) k)]
  have hu : 50*poly k ≤ M k/16 := by
    have hh := pmul f.big (by norm_num : (800:ℝ) ≤ 10^40)
      (show 1 < (8000:ℕ) by decide)
    rw [pow_one] at hh
    linarith only [hh,f.top]
  have hi : (2:ℝ)^(rounds k*halvings k) ≤ exp (M k/16) := by
    rw [← log_le_iff_le_exp (pow_pos (by norm_num : (0:ℝ)<2) _),log_pow,Nat.cast_mul,mul_assoc]
    exact f.rounds_small
  have hx : 1 ≤ (2:ℝ)^(rounds k*halvings k)*slots k := by
    rw [slots_cast]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (M_ge _))
  have le : (2:ℝ) ≤ exp (M k/16) := by
    linarith only [add_one_le_exp (M k/16),f.big,f.p_le]
  rw [show M k/4 = 4*(M k/16) by ring]
  exact init_aux (hs.trans (exp_le_exp.mpr hu)) hi hx le (by linarith only [M_pos k])

end Large
end BorderRank.Exceptional.Stop
