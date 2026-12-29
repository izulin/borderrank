import BorderRank.LineResidual

/-! Sum the pointwise Taylor residual over the active Gaussian list
and normalize by its value before the phase starts. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
variable {k : ℕ} {s : ℝ} {m x y : Pt}

variable {u : Mix ℕ} {X Y : Pt}

theorem expansion_sum (k : ℕ) (u : Mix ℕ) (X Y : Pt) :
    rest k u X Y = (∑ j ∈ u.S, u.B * rem k (smooth k+u.τ j) (u.m j) X Y) /
      u.raw (smooth k) X := by
  have v (i : Bool) : Gauss.X i (velocity u k X) =
      (∑ j ∈ u.S, u.B*G1 i (smooth k+u.τ j) (u.m j) X)/u.raw (smooth k) X := by
    cases i <;> rfl
  have p := u.positive (smooth_pos k).le X
  have eq (j : ℕ) : smooth k+u.τ j-span k=smooth k-span k+u.τ j := by ring
  simp only [rest,v,Fintype.sum_bool,rem,eq,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,
    ← mul_assoc u.B,← sum_mul]
  apply (eq_div_iff p.ne').mpr
  simp only [sub_mul,div_mul_cancel₀ _ p.ne',one_mul,add_mul,mul_right_comm _ (dx _ X Y)]
  unfold Mix.raw
  ring

theorem Active.tail_budget (h : Large k) (a : Active k u)
    (s₁ : smooth k ≤ s) (s₂ : s ≤ M k) (X : Pt) :
    ∑ j ∈ u.S, u.B*(poly k^40 * exp (-(1000*poly k))*G (2*(smooth k+u.τ j)) (u.m j) X) ≤
      u.raw (smooth k) X * (1/s) := by
  have p := positive s₁
  have b := poly_pos k
  have w := u.positive (smooth_pos k).le X
  have e := mul_le_mul_of_nonneg_left (a.far_sum X) (pow_pos b 40).le
  apply le_trans (b:=poly k^40*(u.raw (smooth k) X * exp (-(500*poly k))))
  · apply le_trans _ e
    rw [mul_sum,a.amp]
    refine le_of_eq (sum_congr rfl (fun j _ => ?_))
    rw [add_comm (u.τ j)]
    ring
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ w.le
  rw [le_div_iff₀ p,mul_right_comm]
  have m : poly k^40*s ≤ M k^2 := (mul_le_mul (h.main_ge (by decide)) s₂ p.le
    (M_pos _).le).trans_eq (sq _).symm
  apply le_trans (mul_le_mul_of_nonneg_right (m.trans (exp_scale _ _)) (exp_pos _).le)
  rw [← exp_add,exp_le_one_iff,Nat.cast_ofNat]
  linarith only [b]

theorem Active.all_budget (h : Large k) (a : Active k u)
    (s₁ : smooth k ≤ s) (s₂ : s ≤ M k) (X : Pt) :
    ∑ j ∈ u.S, u.B*budget k (smooth k+u.τ j) (u.m j) X ≤
      u.rate (smooth k) X + u.raw (smooth k) X * (1/s) := by
  simp only [budget,mul_add u.B,sum_add_distrib]
  apply add_le_add _ (a.tail_budget h s₁ s₂ X)
  refine sum_le_sum fun j hj => ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left
    (mul_pos u.large (G_pos (u.posT (smooth_pos k).le hj) _ _)).le (u.time j hj)
    (le_add_of_nonneg_left (smooth_pos _).le)

theorem Active.weighted (h : Large k) (a : Active k u)
    (s₁ : smooth k ≤ s) (s₂ : s ≤ M k) (X : Pt)
    {A : ℝ} (ha : 0 ≤ A) {f : ℕ → ℝ}
    (hf : ∀ j ∈ u.S, |f j| ≤ A*budget k (smooth k+u.τ j) (u.m j) X) :
    |(∑ j ∈ u.S, u.B*f j)/u.raw (smooth k) X| ≤ A*(ratio u k X+1/s) := by
  have p := u.positive (smooth_pos k).le X
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,ratio,mul_assoc,add_mul,div_mul_cancel₀ _ p.ne',
    mul_comm (1/s)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.all_budget h s₁ s₂ X) ha)
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_pos u.large,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hf _ hj) u.large.le

theorem combined : Combined := by
  intro k H μ x u s h a s₁ s₂ r
  have v (j) (hj : j ∈ u.S) : smooth k ≤ smooth k+u.τ j :=
    le_add_of_nonneg_right (u.time _ hj).le
  have := poly_pos k
  constructor
  · intro Y l
    rw [expansion_sum]
    exact a.weighted h s₁ s₂ _ (by positivity) (fun j hj => r.path (v j hj) l)
  simp only [expansion_sum,Law.expect_div,Law.expect_sum,Law.expect_mul]
  exact a.weighted h s₁ s₂ _ (by positivity) (fun j hj => r.mean (v j hj))

end BorderRank.Exceptional.Line
