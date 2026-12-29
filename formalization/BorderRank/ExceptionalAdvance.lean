import BorderRank.ExceptionalConvolution
import BorderRank.ExceptionalMiss

/-! # Charging every continuation to the present reserve -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss Steering Tripod
variable {k i j : ℕ} {s t a : ℝ}

theorem front {i n : ℕ} (f : ℕ → ℝ) (h : i < n) :
    ∑ j ∈ Ico i n, f j = f i + ∑ j ∈ Ico (i+1) n, f j := by
  rw [← sum_Ico_consecutive f (Nat.le_succ i) h,sum_Ico_succ_top le_rfl,
    Ico_self,sum_empty,zero_add]

namespace Roster
variable (r : Roster k) {x : Position} {μ : Steering.Law Position} {γ : ℝ} {H : Arms}

theorem weighted_rest (h : Weight a) (hi : i < rounds k) (p : Pt) :
    ∑ j ∈ Ico (i+1) (rounds k), r.running a i j p/delay k i j ≤
      poly k^3*r.fee i p+M k*dust k := by
  have e := r.weighted_hi h hi.le p
  rw [front _ hi] at e
  exact (le_add_of_nonneg_left (div_nonneg (r.running_pos h le_rfl p)
    (delay_pos le_rfl k).le)).trans e

theorem paid (_h : Weight a) (hi : i < rounds k) (p : Pt) :
    ∑ j ∈ Ico (i+1) (rounds k), r.running a i j p + poly k^2*floor k =
      r.reserve a i p-r.running a i i p := by
  rw [reserve,front _ hi]
  ring

theorem advance_sum (d : Drift) (h : Weight a) (hi : i < rounds k)
    (est : Estimates k H γ (r.grad i (atPoint H x)) x μ) :
    μ.expect (fun y => r.reserve a (i+1) (atPoint H y) *
      r.transport i (atPoint H x) (atPoint H y)) ≤
    r.reserve a i (atPoint H x) - r.running a i i (atPoint H x) +
      span k/poly k^6*(ratio (r.board i) k (atPoint H x)*r.reserve a i (atPoint H x) +
        (poly k^3*r.fee i (atPoint H x)+M k*dust k)+poly k^2*floor k/M k) +
      M k*dust k*M k^12+poly k^2*floor k*dust k := by
  have m := sum_le_sum (s:=Ico (i+1) (rounds k)) fun j hj =>
    r.advance_one d h est (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  simp only [sum_add_distrib,← mul_sum] at m
  have l := r.advance_cash d est
  have z := r.paid h hi (atPoint H x)
  have b := r.weighted_rest h hi (atPoint H x)
  have q := mul_le_mul_of_nonneg_right (r.small_sum (i+1)) (show 0 ≤ M k^12 by have := M_pos k; positivity)
  rw [sum_mul,← mul_sum] at q
  have w : 0 ≤ span k/poly k^6 := div_nonneg (span_pos _).le (pow_pos (poly_pos _) _).le
  have u : 0 ≤ ratio (r.board i) k (atPoint H x) :=
    div_nonneg (r.fee_nonneg i _) (r.total_pos i _).le
  have e := mul_le_mul_of_nonneg_left (show
      ratio (r.board i) k (atPoint H x) *
        (∑ j ∈ Ico (i+1) (rounds k), r.running a i j (atPoint H x) + poly k^2*floor k)
        ≤ ratio (r.board i) k (atPoint H x)*r.reserve a i (atPoint H x) by
      rw [z]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (r.running_pos h le_rfl _)) u) w
  simp only [reserve,add_mul,sum_mul,Steering.Law.expect_add,Steering.Law.expect_sum] at z ⊢
  unfold reserve at e
  linarith only [m,l,z,mul_le_mul_of_nonneg_left b w,q,e]

theorem small_dust (p : Pt) (i : ℕ) :
    M k*dust k*M k^12 ≤ span k/M k*r.total i p := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (M_pos _)]
  have e : M k^14*dust k ≤ floor k := by
    apply (mul_le_mul_of_nonneg_right (exp_scale k _) (dust_pos _).le).trans
    rw [dust,← exp_add,floor,exp_le_exp,Nat.cast_ofNat]
    linarith only [poly_pos k]
  apply le_trans _ ((e.trans (r.total_floor i p)).trans
    (le_mul_of_one_le_left (r.total_pos i p).le (span_one k)))
  exact le_of_eq (by ring)

theorem overhead (p : Pt) (i : ℕ) :
    span k/poly k^6*(M k*dust k + poly k^2*floor k/M k) +
      M k*dust k*M k^12+poly k^2*floor k*dust k ≤ 4*(span k/M k*r.total i p) := by
  have m := M_pos k
  have w := poly_pos k
  have t := span_pos k
  have d := dust_pos k
  have f := floor_pos k
  have c : span k/poly k^6 * (poly k^2*floor k/M k) ≤ span k/M k*r.total i p := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (r.total_floor i p) (by positivity))
    field_simp
    exact one_le_pow₀ (poly_ge k)
  have u : span k/poly k^6 ≤ M k^12 :=
    (div_le_self t.le (one_le_pow₀ (poly_ge k))).trans
      ((r.toLarge.span_high.trans (r.toLarge.main_ge (by decide))).trans
        (le_self_pow₀ (M_ge k) (by decide)))
  have v := (mul_le_mul_of_nonneg_right (floor_small k) (sq_nonneg (poly k))).trans
    (show 1*poly k^2 ≤ M k by rw [one_mul];exact r.toLarge.main_ge (by decide))
  have e := (mul_le_mul_of_nonneg_right v d.le).trans
    (le_mul_of_one_le_right (mul_nonneg m.le d.le) (one_le_pow₀ (M_ge k) (n:=12)))
  linarith only [c,e,mul_le_mul_of_nonneg_right u (mul_nonneg m.le d.le),r.small_dust p i]

theorem priced (h : Weight a) (hi : i < rounds k) (p : Pt) :
    span k/poly k^6*(ratio (r.board i) k p*r.reserve a i p+poly k^3*r.fee i p) +
      (span k/2*energy a (r.grad i p) + 10^8*span k/poly k*ratio (r.board i) k p) *
        r.total i p ≤ r.running a i i p := by
  have z := r.total_pos i p
  have v := r.fee_nonneg i p
  have u := poly_pos k
  have t := span_pos k
  have re : ratio (r.board i) k p*r.total i p = r.fee i p :=
    div_mul_cancel₀ _ z.ne'
  have e : ratio (r.board i) k p*r.reserve a i p ≤ poly k^3*r.fee i p := by
    apply (mul_le_mul_of_nonneg_left (r.reserve_hi h hi.le p)
      (show 0 ≤ ratio (r.board i) k p from div_nonneg v z.le)).trans
    rw [mul_left_comm,re]
  have c : span k/poly k^6*poly k^3 ≤ span k/poly k := by
    field_simp
    exact one_le_pow₀ (poly_ge k)
  have b : r.total i p/2*energy a (r.grad i p)+10^9/poly k*r.fee i p ≤
      Gauss.H (smooth k) p (source k a (r.board i)) := source_low h k (r.board i) p
  rw [running,delay_self,add_mul,mul_assoc (10^8*span k/poly k),re]
  simp only [div_eq_mul_inv] at b c ⊢
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ span k*(poly k^6)⁻¹ by positivity),
    mul_le_mul_of_nonneg_right c v,mul_le_mul_of_nonneg_left b t.le,
    mul_nonneg (show 0 ≤ span k*(poly k)⁻¹ by positivity) v]

theorem advance_raw (d : Drift) (h : Weight a) (hi : i < rounds k)
    (est : Estimates k H γ (r.grad i (atPoint H x)) x μ) :
    μ.expect (fun y => r.reserve a (i+1) (atPoint H y) /
       (r.board i).raw (smooth k-span k) (atPoint H y)) ≤
    r.weight a i (atPoint H x) -
      (span k/2*energy a (r.grad i (atPoint H x)) +
        10^8*span k/poly k*ratio (r.board i) k (atPoint H x)) +
      4*(span k/M k) := by
  have e := r.advance_sum d h hi est
  have z := r.total_pos i (atPoint H x)
  apply le_of_mul_le_mul_left _ z
  rw [mul_add,mul_sub,weight,mul_div_cancel₀ _ z.ne',← μ.expect_mul]
  simp_rw [mul_div_assoc',mul_comm (r.total i (atPoint H x)) (r.reserve a (i+1) _),
    mul_div_assoc]
  unfold transport at e
  simp only [div_eq_mul_inv] at e ⊢
  have c := r.priced h hi (atPoint H x)
  have b := r.overhead (atPoint H x) i
  simp only [div_eq_mul_inv] at c b
  linarith only [e,c,b]

theorem advance (d : Drift) (h : Weight a) (hi : i < rounds k)
    (no : ¬ r.test i (atPoint H x))
    (est : Estimates k H γ (r.grad i (atPoint H x)) x μ) :
    μ.expect (fun y => r.weight a (i+1) (atPoint H y)) ≤
    r.weight a i (atPoint H x) -
      (span k/2*energy a (r.grad i (atPoint H x)) +
        10^8*span k/poly k*ratio (r.board i) k (atPoint H x)) +
      5*(span k/M k) := by
  have e := Steering.Law.mono_on est.path (fun _ hy => r.missed h hi no hy.1)
  rw [μ.expect_add, μ.expect_const] at e
  linarith only [e,r.advance_raw d h hi est]

end Roster
end BorderRank.Exceptional.Line
