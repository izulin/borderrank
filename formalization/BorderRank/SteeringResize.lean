import BorderRank.SteeringLeaf

/-!
The integer dilation for Lemma E.4. With E=R², B=AE, C=E+4
the new x dilation is floor(Cd/B)+1, and similarly for y. Enlarging
the denominator by a factor D bounds the combined rounding error.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Resize
open ThinMatmul.Border
universe u

variable {A B C D d e k l x y K H G J M N P V E : ℕ}

def dilation (B C d : ℕ) := C*d/B+1

theorem positive (B C d : ℕ) : 0 < dilation B C d := Nat.succ_pos _

theorem lower (h : 0 < B) (C d : ℕ) : C*d ≤ B*dilation B C d :=
  (Nat.lt_mul_div_succ _ h).le

theorem upper (h : B*D ≤ d) (C : ℕ) : D*B*dilation B C d ≤ (D*C+1)*d := by
  have hu : B*dilation B C d ≤ C*d+B := by
    unfold dilation
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left D hu).trans
  nlinarith only [h]

theorem lower_coord (h : 0 < B) (C d x : ℕ) :
    C*(d*(x/dilation B C d)) ≤ B*x := by
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (lower h C d)).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B (Nat.mul_div_le _ _))

theorem upper_coord (h : 0 < B) (ht : 0 < D) (hd : B*D ≤ d) (C x : ℕ) :
    D*B*x < (D*C+1)*(d*(x/dilation B C d)+d) := by
  have hu := Nat.lt_mul_div_succ x (positive B C d)
  apply (Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos ht h)).trans_le
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (upper hd C)).trans (by exact le_of_eq (by ring))

theorem fit (f : Wedge) (h : 0 < B) (ht : 0 < D)
    (hd : B*D ≤ f.d) (he : B*D ≤ f.e)
    (hmin : (D*C+1)*(K+f.d+f.e) ≤ D*B*N) (hmax : B*(N+M) ≤ C*(K+G)) :
    f.fits G K M N (dilation B C f.d) (dilation B C f.e) := by
  intro x y hlo hhi
  constructor
  · have hx := upper_coord h ht hd C x
    have hy := upper_coord h ht he C y
    have hxy := Nat.add_lt_add hx hy
    rw [← Nat.mul_add, ← Nat.mul_add] at hxy
    have hs := (hmin.trans (Nat.mul_le_mul_left (D*B) hlo)).trans_lt hxy
    have := Nat.lt_of_mul_lt_mul_left hs
    unfold Wedge.deg
    omega
  · have hxy := Nat.add_le_add (lower_coord h C f.d x) (lower_coord h C f.e y)
    rw [← Nat.mul_add,← Nat.mul_add] at hxy
    exact Nat.lt_of_mul_lt_mul_left (hxy.trans_lt
      ((Nat.mul_lt_mul_of_pos_left hhi h).trans_le hmax))

theorem dilation_cost {f : Wedge} (hd : B ≤ f.d) (he : B ≤ f.e) (C : ℕ) :
    B^2 * (dilation B C f.d * dilation B C f.e) ≤ (C+1)^2 * (f.d*f.e) := by
  have h₁ := upper (D:=1) (d:=f.d) (B:=B) (by simpa using hd) C
  have h₂ := upper (D:=1) (d:=f.e) (B:=B) (by simpa using he) C
  simp only [one_mul] at h₁ h₂
  exact le_trans (le_of_eq (by ring :
    B^2 * (dilation B C f.d * dilation B C f.e) =
    B*dilation B C f.d * (B*dilation B C f.e))) ((Nat.mul_le_mul h₁ h₂).trans (by
      exact le_of_eq (by ring)))

theorem retention (f : Wedge) (hE : 10 ≤ E)
    (hd : A*E ≤ f.d) (he : A*E ≤ f.e) (J : ℕ) :
    ((J:ℝ)*A^2*(1-10/(E:ℝ))) * Farey.mass f ≤
      ((J/(dilation (A*E) (E+4) f.d * dilation (A*E) (E+4) f.e):ℕ):ℝ) + 1 := by
  let k := dilation (A*E) (E+4) f.d
  let l := dilation (A*E) (E+4) f.e
  have hp : 0 < (E:ℝ) := by exact_mod_cast (by omega : 0 < E)
  have hE' : 10 ≤ (E:ℝ) := by exact_mod_cast hE
  have hf : 0 < (f.d:ℝ)*f.e := by exact_mod_cast f.pos_area
  have hbound : ((A:ℝ)*E)^2 * ((k:ℝ)*l) ≤ ((E:ℝ)+5)^2 * ((f.d:ℝ)*f.e) := by
    have hi := dilation_cost (f:=f) hd he (E+4)
    exact_mod_cast hi
  have hsave : (A:ℝ)^2*(1-10/(E:ℝ))*((k:ℝ)*l) ≤ (f.d:ℝ)*f.e := by
    have h₁ := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hE')
    have h₂ : ((E:ℝ)+5)^2*((E:ℝ)-10) ≤ (E:ℝ)^3 := by
      linarith
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (E:ℝ)^3)
    calc
      _ = ((A:ℝ)*E)^2 * ((k:ℝ)*l)*((E:ℝ)-10) := by field_simp
      _ ≤ _ := h₁
      _ = ((f.d:ℝ)*f.e)*(((E:ℝ)+5)^2*((E:ℝ)-10)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hf.le
  have hkl : 0 < k*l := Nat.mul_pos (positive ..) (positive ..)
  have hJ : (J:ℝ) ≤ (((J/(k*l):ℕ):ℝ)+1)*((k:ℝ)*l) := by
    rw [add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=J) hkl).le
  have hkl' : 0 < (k:ℝ)*l := by exact_mod_cast hkl
  rw [Farey.mass,mul_one_div,div_le_iff₀ hf]
  apply le_of_mul_le_mul_right _ hkl'
  have h₁ := mul_le_mul_of_nonneg_left hsave (Nat.cast_nonneg (α:=ℝ) J)
  have h₂ := mul_le_mul_of_nonneg_right hJ hf.le
  change (J:ℝ)*A^2*(1-10/(E:ℝ))*((k:ℝ)*l) ≤
    (((J/(k*l):ℕ):ℝ) + 1)*((f.d:ℝ)*f.e)*((k:ℝ)*l)
  linarith only [h₁,h₂]

end BorderRank.Steering.Resize
