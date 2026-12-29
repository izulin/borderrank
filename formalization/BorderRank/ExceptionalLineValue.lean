import BorderRank.ExceptionalAdvance
import BorderRank.ExceptionalOpening
import BorderRank.ExceptionalCapPrice

/-! # A finite submartingale for the marked line -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss Steering Tripod Tripod.Walk Planar
variable {k i n : ℕ} {a γ Z : ℝ} {H : Arms} {x : Position} {μ : Steering.Law Position}

theorem cap_le (k : ℕ) (Z : ℝ) : capPrice k Z ≤ Z := by
  unfold capPrice
  exact sub_le_self _ (by positivity)

theorem cap_fail (bad : poly k^2/8 ≤ |Z|) : capPrice k Z ≤ -(poly k^2/8) := by
  rcases le_total Z 0 with hn | hp
  · rw [abs_of_nonpos hn] at bad
    linarith only [cap_le k Z,bad]
  rw [abs_of_nonneg hp] at bad
  rw [capPrice,max_eq_left hp]
  have e : 2*Z ≤ 16/poly k^2*Z^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (poly_pos _))]
    linarith only [mul_le_mul_of_nonneg_left bad hp]
  linarith only [bad,e]

theorem cap_upper (k : ℕ) (Z : ℝ) : capPrice k Z ≤ poly k^2/8 := by
  rcases le_total (poly k^2/8) |Z| with h|h
  · linarith only [cap_fail h,sq_nonneg (poly k)]
  exact (cap_le k Z).trans ((le_abs_self Z).trans h)

theorem increment (H : Arms) (k i : ℕ) (x y : Position) :
    Stop.excess H (tick k (i+1)) y =
      Stop.excess H (tick k i) x + cash (z H) (span k) x y := by
  rw [cash,← Stop.rate_eq,rate_sub,tick_succ]
  unfold Stop.excess
  ring

theorem error_budget (k : ℕ) : exp (-(5*poly k)) ≤ span k/M k := by
  rw [le_div_iff₀ (M_pos _)]
  apply (mul_le_mul_of_nonneg_left (exp_main k) (exp_pos _).le).trans
  rw [← exp_add]
  exact (exp_le_one_iff.mpr (by linarith only [poly_pos k])).trans (span_one _)

namespace Roster
variable (r : Roster k)

def value (H : Arms) (a : ℝ) (i n : ℕ) (x : Position) :=
  exp (threshold k r.ν a) *
    (capPrice k (Stop.excess H (tick k i) x) - r.weight a i (atPoint H x) -
      threshold k r.ν a - n*(6*(span k/M k)))

theorem initial_value (h : Weight a) (large : 10^9 ≤ log (poly k)) (H : Arms) :
    exp (threshold k r.ν a) ≤ r.value H a 0 (rounds k) first := by
  have he : Stop.excess H 0 first = 0 := by
    simp [Stop.excess,first,Stop.rate_eq,dot]
  have hx : atPoint H first = 0 := by
    simp [atPoint,axes,Prod.ext_iff]
  rw [value,tick_zero,he,hx,capPrice,max_self,zero_pow (by decide),mul_zero,sub_zero,
    zero_sub]
  apply le_mul_of_one_le_right (exp_pos _).le
  have b : (rounds k:ℝ)*(6*(span k/M k)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_one (M_pos k)]
    linarith only [r.toLarge.rounds_small,M_pos k]
  linarith only [b,r.opening h large]

theorem threshold_low (h : Weight a) : -(poly k^2/8) ≤ threshold k r.ν a := by
  have b := pmul r.big (by norm_num : (56008:ℝ) ≤ 10^40) (by decide : 1 < 2)
  rw [pow_one] at b
  linarith only [r.threshold_le h,b]

theorem last (h : Weight a) (x : Position) (H : Arms) :
    r.value H a (rounds k) 0 x ≤ 0 := by
  rw [value,exhausted,Nat.cast_zero,zero_mul,sub_zero]
  apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
  linarith only [r.threshold_low h,sq_nonneg (poly k),
    cap_upper k (Stop.excess H (tick k (rounds k)) x)]

theorem safe (h : Weight a) (hv : 0 < r.value H a i n x) :
    |Stop.excess H (tick k i) x| ≤ poly k^2/8 := by
  rw [value] at hv
  have v := pos_of_mul_pos_right hv (exp_pos _).le
  have b : 0 ≤ (n:ℝ)*(6*(span k/M k)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (div_nonneg (span_pos _).le (M_pos _).le))
  by_contra! hb
  linarith only [cap_fail hb.le,v,b,r.threshold_low h,r.weight_pos h i (atPoint H x)]

theorem payout (h : Weight a) (H : Arms) (i n : ℕ) (x : Position) :
    r.value H a i n x ≤ exp (Stop.excess H (tick k i) x) := by
  have b : 0 ≤ (n:ℝ)*(6*(span k/M k)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (div_nonneg (span_pos _).le (M_pos _).le))
  rw [value]
  calc
    _ ≤ exp (threshold k r.ν a) * exp (Stop.excess H (tick k i) x - threshold k r.ν a) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply le_trans _ (add_one_le_exp _)
      linarith only [b,r.weight_pos h i (atPoint H x),cap_le k (Stop.excess H (tick k i) x)]
    _ = _ := by rw [← exp_add,add_sub_cancel]

theorem improve (d : Drift) (h : Weight (direction γ)) (hi : i < rounds k)
    (no : ¬ r.test i (atPoint H x))
    (ok : |Stop.excess H (tick k i) x| ≤ poly k^2/8)
    (est : Estimates k H γ (r.grad i (atPoint H x)) x μ) (n : ℕ) :
    r.value H (direction γ) i (n+1) x ≤ μ.expect (r.value H (direction γ) (i+1) n) := by
  have e := r.advance d h hi no est
  have c := (r.active i).cap_price r.toLarge h.low h.high est _ (abs_le.mp ok).2
  simp_rw [← increment] at c
  unfold grad at e
  change _ ≤ μ.expect (fun y => r.value H (direction γ) (i+1) n y)
  simp only [value,Nat.cast_succ,Steering.Law.expect_mul,Steering.Law.expect_sub,
    Steering.Law.expect_const]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [c,e,error_budget k]

end Roster
end BorderRank.Exceptional.Line
