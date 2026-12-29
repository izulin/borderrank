import BorderRank.ExceptionalGaussFlow

/-! # Gaussian moments and first derivatives, one axis at a time -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t : ℝ}

def X (b : Bool) (p : Pt) := if b then p.1 else p.2
def pair (b : Bool) (x y : ℝ) : Pt := if b then (x,y) else (y,x)
def dx (b : Bool) (m p : Pt) := X b p - X b m
def drift (b : Bool) (t : ℝ) (m p : Pt) := -dx b m p / t
def G1 (b : Bool) (t : ℝ) (m p : Pt) := drift b t m p * G t m p
def G2 (b : Bool) (t : ℝ) (m p : Pt) := (drift b t m p ^ 2 - 1/t) * G t m p
def Partial (b : Bool) (f g : Fn) := ∀ x y, HasDerivAt (fun r => f (pair b r y))
    (g (pair b x y)) x

@[simp] theorem X_pair (b : Bool) (x y : ℝ) : X b (pair b x y) = x := by cases b <;> rfl
@[simp] theorem X_pair' (b : Bool) (x y : ℝ) : X (!b) (pair b x y) = y := by cases b <;> rfl
@[simp] theorem pair_X (b : Bool) (x : Pt) : pair b (X b x) (X (!b) x) = x := by
  cases b <;> rfl
theorem continuous_X (b : Bool) : Continuous (X b) := by cases b <;> unfold X <;> simp <;> fun_prop
theorem continuous_pair (b : Bool) (y : ℝ) : Continuous (fun x => pair b x y) := by
  cases b <;> simp only [pair,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
theorem X_join (b : Bool) (s t : ℝ) (p q : Pt) :
    X b (join s t p q) = mix s t (X b p) (X b q) := by cases b <;> rfl

theorem G_axis (b : Bool) (t : ℝ) (p : Pt) (x y : ℝ) :
    G t p (pair b x y) = bell t (X b p) x * bell t (X (!b) p) y := by
  cases b <;> simp [G,pair,X,mul_comm]

theorem G_deriv (b : Bool) (ht : 0 < t) (p : Pt) : Partial b (G t p) (G1 b t p) := by
  intro x y
  simp only [G1,drift,dx,X_pair,G_axis]
  rw [← mul_assoc]
  exact (bell_deriv ht _ _).mul_const _

theorem G1_deriv (b : Bool) (ht : 0 < t) (p : Pt) : Partial b (G1 b t p) (G2 b t p) := by
  intro x y
  have hu : HasDerivAt (fun r => drift b t p (pair b r y)) (-1/t) x := by
    simp only [drift,dx,X_pair]
    exact (((hasDerivAt_id' x).sub_const _).neg.div_const _)
  convert hu.mul (G_deriv b ht p x y) using 1
  · rfl
  unfold G2 G1;ring

theorem dx_int (b : Bool) (ht : 0 < t) (p : Pt) (i : ℕ) (hi : i ≤ 2) :
    Integrable (fun x => dx b p x ^ i * G t p x) := by
  cases b
  · simpa only [G,dx,X,Bool.false_eq_true,ite_false,mul_left_comm] using!
      (bell_int ht p.1).mul_prod (moment_int ht p.2 i hi)
  simpa only [G,dx,X,ite_true,mul_assoc] using!
    (moment_int ht p.1 i hi).mul_prod (bell_int ht p.2)

theorem dx_mean (b : Bool) (ht : 0 < t) (p : Pt) : ∫ x, dx b p x * G t p x = 0 := by
  cases b
  · have e := integral_prod_mul (μ:=volume) (ν:=volume) (bell t p.1)
      (fun x => (x-p.2)*bell t p.2 x)
    rw [bell_first ht,mul_zero] at e
    simpa only [G,dx,X,Bool.false_eq_true,ite_false,mul_left_comm] using! e
  have e := integral_prod_mul (μ:=volume) (ν:=volume)
    (fun x => (x-p.1)*bell t p.1 x) (bell t p.2)
  rw [bell_first ht,zero_mul] at e
  simpa only [G,dx,X,ite_true,mul_assoc] using! e

theorem dx_second (b : Bool) (ht : 0 < t) (p : Pt) : ∫ x, dx b p x ^ 2 * G t p x = t := by
  cases b
  · have e := integral_prod_mul (μ:=volume) (ν:=volume) (bell t p.1)
      (fun x => (x-p.2)^2*bell t p.2 x)
    rw [bell_second ht,bell_integral ht,one_mul] at e
    simpa only [G,dx,X,Bool.false_eq_true,ite_false,mul_left_comm] using! e
  have e := integral_prod_mul (μ:=volume) (ν:=volume)
    (fun x => (x-p.1)^2*bell t p.1 x) (bell t p.2)
  rw [bell_second ht,bell_integral ht,mul_one] at e
  simpa only [G,dx,X,ite_true,mul_assoc] using! e

theorem dx1_int (b : Bool) (ht : 0 < t) (p : Pt) :
    Integrable (fun x => dx b p x * G t p x) := by
  simpa only [pow_one] using dx_int b ht p 1 (by decide)

theorem affine (b : Bool) (ht : 0 < t) (p : Pt) (u v : ℝ) :
    ∫ x, (u+v*dx b p x)*G t p x = u := by
  simp only [add_mul,mul_assoc,integral_add ((G_int ht p).const_mul u)
    ((dx1_int b ht p).const_mul v),integral_const_mul,G_one ht,dx_mean b ht,
    mul_one,mul_zero,add_zero]

theorem square (b : Bool) (ht : 0 < t) (p : Pt) (u v : ℝ) :
    ∫ x, (u+v*dx b p x)^2*G t p x = u^2+v^2*t := by
  have e (x) : (u+v*dx b p x)^2*G t p x = (u^2*G t p x + (2*u*v)*(dx b p x*G t p x))
      + v^2*(dx b p x^2*G t p x) := by ring
  have h₁ := (G_int ht p).const_mul (u^2)
  have h₂ := (dx1_int b ht p).const_mul (2*u*v)
  have h₃ := (dx_int b ht p 2 le_rfl).const_mul (v^2)
  simp_rw [e]
  have h₄ : Integrable (fun x => u^2*G t p x + (2*u*v)*(dx b p x*G t p x)) := h₁.add h₂
  rw [integral_add h₄ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,G_one ht,dx_mean b ht,dx_second b ht,mul_one,mul_zero,add_zero]

end BorderRank.Exceptional.Gauss
