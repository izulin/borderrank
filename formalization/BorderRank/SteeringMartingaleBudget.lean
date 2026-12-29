import BorderRank.SteeringMartingaleBounds

/-! # Composition of the discrepancy estimates -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Law
open Real

variable {α β : Type*} {μ : Law α} {f g : α → ℝ} {C D : ℝ}

/-- The normalization allows the entire error of a single move to
lie in the interval where exp x ≤ 1 + 2x. -/
def Budget (μ : Law α) (f : α → ℝ) (C : ℝ) : Prop :=
  μ.expect f ≤ 512*C ∧ μ.expect (fun x => exp (f x/512)) ≤ exp (2*C)

theorem Budget.mono (h : Budget μ f C) (hfg : ∀ x, g x ≤ f x) (hcd : C ≤ D) :
    Budget μ g D := by
  constructor
  · exact (μ.mono hfg).trans (h.1.trans (by linarith))
  · apply le_trans (μ.mono (g := fun x => exp (f x/512))
      (fun x => exp_le_exp.mpr (by linarith [hfg x])))
    apply h.2.trans
    rw [exp_le_exp]
    linarith

theorem Budget.const (μ : Law α) (h : 0 ≤ C) :
    Budget μ (fun _ => 512*C) C := by
  unfold Budget
  rw [expect_const,expect_const,exp_le_exp]
  constructor <;> linarith

theorem Budget.bind {k : α → Law β} {g : α → β → ℝ} {u : β → ℝ}
    (h : Budget μ f C) (h' : ∀ x, Budget (k x) (g x) D)
    (hu : ∀ x y, u y ≤ f x + g x y) :
    Budget (μ.bind k) u (C+D) := by
  unfold Budget
  rw [expect_bind,expect_bind]
  constructor
  · apply le_trans (μ.mono (g := fun x => f x + 512*D) (fun x => by
      apply le_trans ((k x).mono (hu x))
      rw [expect_add,expect_const]
      exact add_le_add le_rfl (h' x).1))
    rw [expect_add,expect_const]
    linarith only [h.1]
  · apply le_trans (μ.mono (g := fun x => exp (2*D)*exp (f x/512)) (fun x => by
      apply le_trans ((k x).mono (g := fun y => exp (f x/512)*exp (g x y/512)) (fun y => by
        rw [← exp_add,exp_le_exp]
        linarith only [hu x y]))
      rw [expect_mul,mul_comm (exp (2*D))]
      exact mul_le_mul_of_nonneg_left (h' x).2 (exp_pos _).le))
    rw [expect_mul,mul_add,exp_add,mul_comm (exp (2*C))]
    exact mul_le_mul_of_nonneg_left h.2 (exp_pos _).le

theorem Budget.increase (h : Budget μ f C) (hd : 0 ≤ D)
    (hg : ∀ x, g x ≤ f x + 512*D) : Budget μ g (C+D) := by
  constructor
  · apply le_trans (μ.mono hg)
    rw [expect_add,expect_const]
    linarith only [h.1]
  · apply le_trans (μ.mono (g := fun x => exp (2*D)*exp (f x/512)) (fun x => by
      rw [← exp_add,exp_le_exp]
      linarith only [hg x,hd]))
    rw [expect_mul,mul_add,exp_add,mul_comm (exp (2*C))]
    exact mul_le_mul_of_nonneg_left h.2 (exp_pos _).le

theorem Budget.fourth (h : Budget μ f C) (hf : ∀ x, 0 ≤ f x) :
    μ.expect (fun x => f x^4) ≤ 2048^4*exp (2*C) := by
  apply le_trans (μ.mono (g := fun x => 2048^4*exp (f x/512)) (fun x => by
    have h₁ : f x ≤ 2048*exp (f x/2048) := by linarith only [add_one_le_exp (f x/2048)]
    apply le_trans (pow_le_pow_left₀ (hf x) h₁ 4)
    rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat,show 4*(f x/2048) = f x/512 by ring]))
  rw [expect_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

theorem exp_small {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 1/2) :
    exp x ≤ 1+2*x := by
  apply (exp_bound_div_one_sub_of_interval h₁ (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem Budget.small {p u v : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) {x y : α}
    (hx : f x ≤ u) (hy : f y ≤ v) (hu : 0 ≤ u) (hv : u ≤ v) (hmax : v ≤ 256)
    (hc : (1-p)*u+p*v ≤ 512*C) :
    Budget (.split p lo hi (.pure x) (.pure y)) f C := by
  have he (a b : ℝ) (ha : a ≤ b) (hb : 0 ≤ b) (hb' : b ≤ 256) :
      exp (a/512) ≤ 1+2*(b/512) :=
    (exp_le_exp.mpr (by linarith : a/512 ≤ b/512)).trans
      (exp_small (by positivity) (by linarith))
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left hy lo)).trans hc
  · simp only [expect]
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (he _ _ hx hu (hv.trans hmax)) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (he _ _ hy (hu.trans hv) hmax) lo))
    linarith only [hc,add_one_le_exp (2*C)]

end BorderRank.Steering.Law
