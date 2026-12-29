import BorderRank.ExceptionalAxes

/-! # Change of centers and convolution of derivative kernels -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t : ℝ}

theorem shift_drift (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q x : Pt) :
    drift b t q x = drift b (s+t) q p + (-1/t)*dx b (join s t p q) x := by
  unfold drift dx
  rw [X_join,mix]
  field_simp
  ring

theorem shift_dx (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q x : Pt) :
    dx b p x = s*drift b (s+t) q p + 1*dx b (join s t p q) x := by
  unfold drift dx
  rw [X_join,mix]
  field_simp
  ring

theorem H_shift (hs : 0 < s) (ht : 0 < t) (p q : Pt) (f : Fn) :
    H s p (fun x => f x*G t q x) = G (s+t) p q *
      ∫ x, f x*G (time s t) (join s t p q) x := by
  unfold H
  have h (x) : G s p x * (f x*G t q x) =
      G (s+t) p q*(f x*G (time s t) (join s t p q) x) := by
    rw [mul_left_comm, G_product hs ht,mul_left_comm]
  simp_rw [h,integral_const_mul]

theorem H_G1 (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q : Pt) :
    H s p (G1 b t q) = G1 b (s+t) q p := by
  unfold G1
  rw [H_shift hs ht]
  simp_rw [shift_drift b hs ht p q]
  rw [affine _ (time_pos hs ht),G_symm,mul_comm]

theorem H_G2 (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q : Pt) :
    H s p (G2 b t q) = G2 b (s+t) q p := by
  let m := join s t p q
  let v := time s t
  let u := drift b (s+t) q p
  have hv : 0 < v := time_pos hs ht
  have hi : Integrable (fun x => (u+(-1/t)*dx b m x)^2*G v m x) := by
    have e (x) : (u+(-1/t)*dx b m x)^2*G v m x =
        u^2*G v m x + (2*u*(-1/t))*(dx b m x*G v m x) +
        (-1/t)^2*(dx b m x^2*G v m x) := by ring
    simp_rw [e]
    exact (((G_int hv m).const_mul _).add ((dx1_int b hv m).const_mul _)).add
      ((dx_int b hv m 2 le_rfl).const_mul _)
  unfold G2
  rw [H_shift hs ht]
  simp_rw [shift_drift b hs ht p q,sub_mul]
  rw [integral_sub hi ((G_int hv m).const_mul _),square b hv,integral_const_mul,
    G_one hv,G_symm]
  unfold v time u
  field_simp
  ring

theorem H_dx (b : Bool) (hs : 0 < s) (ht : 0 < t) (p q : Pt) :
    H s p (fun x => dx b p x * G t q x) = s * G1 b (s+t) q p := by
  rw [H_shift hs ht]
  simp_rw [shift_dx b hs ht p q]
  rw [affine _ (time_pos hs ht),G_symm,G1]
  ring

theorem G1_int (b : Bool) (ht : 0 < t) (p : Pt) : Integrable (G1 b t p) := by
  have e (x) : G1 b t p x = (-1/t)*(dx b p x*G t p x) := by unfold G1 drift;ring
  simp_rw [show G1 b t p = _ from funext e]
  exact (dx1_int b ht p).const_mul _

theorem G2_int (b : Bool) (ht : 0 < t) (p : Pt) : Integrable (G2 b t p) := by
  have e (x) : G2 b t p x = (1/t^2)*(dx b p x^2*G t p x) - (1/t)*G t p x := by
    unfold G2 drift;ring
  rw [show G2 b t p = _ from funext e]
  exact ((dx_int b ht p 2 le_rfl).const_mul _).sub ((G_int ht p).const_mul _)

theorem Nice.dxpow (b : Bool) (ht : 0 < t) (p : Pt) (d : ℕ) (hd : d ≤ 2) :
    Nice (fun x => dx b p x ^ d * G t p x) := by
  have hn := norming_pos
  have h₀ := sqrt_pos.mpr ht
  have hb (x : ℝ) : |x|^d*base t x ≤ 1+4*t := by
    apply le_trans _ ((base_bound ht x).trans (mul_le_of_le_one_right
      (by positivity) (base_one (by positivity) x)))
    apply mul_le_mul_of_nonneg_right _ (base_pos ..).le
    interval_cases d
    · simp [sq_nonneg]
    · rw [pow_one]
      linarith only [sq_nonneg (|x|-1/2),sq_abs x]
    simp
  have hx := continuous_X b
  refine ⟨by unfold dx G bell base; fun_prop,(1+4*t)/(√t*norming)^2,fun x => ?_⟩
  have he : G t p x = base t (dx b p x) * base t (dx (!b) p x) / (√t*norming)^2 := by
    cases b <;> simp [G,bell,dx,X,div_mul_div_comm, sq,mul_comm]
  rw [abs_mul,abs_pow,abs_of_pos (G_pos ht ..),he,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (by have := base_pos t (dx b p x); positivity)
      (base_one ht _)).trans (hb _)) (by positivity)

theorem Nice.G1 (b : Bool) (ht : 0 < t) (p : Pt) : Nice (Gauss.G1 b t p) := by
  have e : Gauss.G1 b t p = fun x => (-1/t)*(dx b p x^1*G t p x) := by
    funext x; unfold Gauss.G1 drift;ring
  rw [e]
  exact (Nice.const _).times (Nice.dxpow b ht p _ (by decide))

theorem Nice.G2 (b : Bool) (ht : 0 < t) (p : Pt) : Nice (Gauss.G2 b t p) := by
  have e : Gauss.G2 b t p = fun x =>
      (1/t^2)*(dx b p x^2*G t p x) - (1/t)*G t p x := by
    funext x; unfold Gauss.G2 drift;ring
  rw [e]
  exact ((Nice.const _).times (Nice.dxpow b ht p _ le_rfl)).sub
    ((Nice.const _).times (Nice.gauss ht p))

end BorderRank.Exceptional.Gauss
