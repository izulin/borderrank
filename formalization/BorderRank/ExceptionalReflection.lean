import BorderRank.ExceptionalByParts

/-! # On every circle centered on the horizontal line, the even part
of the log density increases with the absolute horizontal coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {b : Bool} {x y m : Pt}

theorem even_exp {u v : ℝ} (h : |u| ≤ |v|) :
    exp u + exp (-u) ≤ exp v + exp (-v) := by
  have hh : exp |u|+exp (-|u|) ≤ exp |v|+exp (-|v|) := by
    have p := exp_pos |u|
    have q := exp_pos |v|
    have t := exp_le_exp.mpr h
    have e := one_le_exp_iff.mpr (add_nonneg (abs_nonneg u) (abs_nonneg v))
    rw [exp_add] at e
    rw [exp_neg,exp_neg]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr e)]
  have a := cosh_abs u
  have b := cosh_abs v
  rw [cosh_eq,cosh_eq] at a b
  linarith only [hh,a,b]

def cir (m x : Pt) (t : ℝ) (p : Pt) :=
  (-(m.1-p.1)^2 - (x.1^2+x.2^2))/(2*t)
def angle (m : Pt) (t : ℝ) (p : Pt) := (p.1-m.1)/t

theorem on_circle (m x : Pt) (hm : m.2 = 0) (hp : y.2 = 0) (t : ℝ) :
    G t y (x+m) = exp (cir m x t y + angle m t y*x.1)/(√t*norming)^2 := by
  unfold G bell base
  rw [div_mul_div_comm,← exp_add,← sq]
  simp only [Prod.fst_add,Prod.snd_add,hm,hp,sub_zero,add_zero,cir,angle]
  ring

theorem decompose (u : Mix I) (t : ℝ) (hm : m.2 = 0) (x : Pt) :
    ∃ (A B : I → ℝ), (∀ i ∈ u.S, 0 ≤ A i) ∧ ∀ y : Pt,
      y.1^2+y.2^2 = x.1^2+x.2^2 →
      u.raw t (y+m) = u.e + ∑ i ∈ u.S, A i * exp (B i*y.1) := by
  refine ⟨fun i => u.B*exp (cir m x (t+u.τ i) (u.m i))/(√(t+u.τ i)*norming)^2,
    fun i => angle m (t+u.τ i) (u.m i),fun i _ => ?_,fun y hy => ?_⟩
  · have := u.large
    positivity
  unfold Mix.raw
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [on_circle m y hm (u.axis i hi),exp_add]
  simp only [cir,hy]
  ring

theorem tilt_product {A B : I → ℝ} (S : Finset I) (hA : ∀ i ∈ S, 0 ≤ A i)
    {x y : ℝ} (h : |x| ≤ |y|) :
    (∑ i ∈ S, A i*exp (B i*x))*(∑ j ∈ S, A j*exp (B j*(-x))) ≤
      (∑ i ∈ S, A i*exp (B i*y))*(∑ j ∈ S, A j*exp (B j*(-y))) := by
  let C (z : ℝ) (i j : I) := (A i*exp (B i*z))*(A j*exp (B j*(-z)))
  have e (z) : (∑ i ∈ S, ∑ j ∈ S, (C z i j + C z j i)) =
      2*((∑ i ∈ S, A i*exp (B i*z))*(∑ j ∈ S, A j*exp (B j*(-z)))) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i j => C z j i)]
    simp only [C,← mul_sum,← sum_mul,two_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← e,← e]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have a (z) : C z i j+C z j i =
      A i*A j*(exp ((B i-B j)*z) + exp (-((B i-B j)*z))) := by
    rw [show (B i-B j)*z = B i*z+B j*(-z) by ring,
      show -(B i*z+B j*(-z))= B j*z+B i*(-z) by ring,exp_add,exp_add]
    unfold C;ring
  rw [a,a]
  exact mul_le_mul_of_nonneg_left (even_exp (by
    rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_left h (abs_nonneg _)))
    (mul_nonneg (hA i hi) (hA j hj))

theorem tilt {A B : I → ℝ} (S : Finset I) (hA : ∀ i ∈ S, 0 ≤ A i)
    {x y : ℝ} (h : |x| ≤ |y|) (hc : 0 ≤ c) :
    (c+∑ i ∈ S, A i*exp (B i*x))*(c+∑ j ∈ S, A j*exp (B j*(-x))) ≤
      (c+∑ i ∈ S, A i*exp (B i*y))*(c+∑ j ∈ S, A j*exp (B j*(-y))) := by
  have e : (∑ i ∈ S, A i*exp (B i*x))+(∑ j ∈ S, A j*exp (B j*(-x))) ≤
      (∑ i ∈ S, A i*exp (B i*y))+(∑ j ∈ S, A j*exp (B j*(-y))) := by
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add,← mul_add,mul_neg,mul_neg]
    exact mul_le_mul_of_nonneg_left (even_exp (by
      rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_left h (abs_nonneg _))) (hA _ hi)
  linarith only [mul_le_mul_of_nonneg_left e hc,tilt_product (B:=B) S hA h]

def reflect (u : Mix I) (t : ℝ) (m x : Pt) :=
  log (u.raw t (x+m)) + log (u.raw t (-x+m))

theorem reflect_le (u : Mix I) (ht : 0 ≤ t) (hm : m.2 = 0)
    (hx : |x.1| ≤ |y.1|) (h : x.1^2+x.2^2 = y.1^2+y.2^2) :
    reflect u t m x ≤ reflect u t m y := by
  obtain ⟨A,B,hA,e⟩ := decompose u t hm x
  unfold reflect
  rw [← log_mul (u.positive ht _).ne' (u.positive ht _).ne',
    ← log_mul (u.positive ht _).ne' (u.positive ht _).ne']
  apply log_le_log (mul_pos (u.positive ht _) (u.positive ht _))
  rw [e x rfl,e (-x) (by simp),e y h.symm,e (-y) (by simpa using h.symm)]
  exact tilt (B:=B) u.S hA hx u.pos.le

theorem reflect_sign (u : Mix I) (ht : 0 ≤ t) (hm : m.2 = 0) (x : Pt) :
    0 ≤ (x.1^2-x.2^2)*(reflect u t m x-reflect u t m x.swap) := by
  have eq : x.1^2+x.2^2 = x.swap.1^2+x.swap.2^2 := add_comm ..
  rcases le_total |x.1| |x.2| with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sq_le_sq.mpr h))
      (sub_nonpos.mpr (reflect_le u ht hm h eq))
  exact mul_nonneg (sub_nonneg.mpr (sq_le_sq.mpr h))
    (sub_nonneg.mpr (reflect_le u ht hm h eq.symm))

end BorderRank.Exceptional.Gauss
