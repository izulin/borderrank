import BorderRank.SteeringLoss
import BorderRank.SteeringDyadic

/-! Sizes of the auxiliary polynomial multiplications throughout a stage. -/
noncomputable section
namespace BorderRank.Steering.Clock
open Resize
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {r d H K a i : ℕ}

/-- Each move removes four P degrees from H. Dividing K by the
accumulated doubling factor bounds the total rounding error by two
P degrees per move. -/
structure Sizes (r a i H K : ℕ) : Prop where
  high : H ≤ r^200
  low : r^200 ≤ H + 4 * i * r^30
  main : a*r^200 ≤ K
  tail : K ≤ a*(r^200+2*i*r^30)

theorem Sizes.initial (r a : ℕ) : Sizes r a 0 (r^200) (a*r^200) :=
  ⟨le_rfl,by simp,le_rfl,by simp⟩

theorem Sizes.double (s : Sizes r a i H K) : Sizes r (2*a) i H (2*K) :=
  ⟨s.high,s.low,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ s.main,
    by rw [mul_assoc]; exact Nat.mul_le_mul_left _ s.tail⟩

theorem Sizes.move (s : Sizes r a i H K) (ha : 1 ≤ a) (hd : d ≤ r) :
    Sizes r a (i+1) (H-4*d^30) (K+2*d^30) := by
  have f := Nat.pow_le_pow_left hd 30
  refine ⟨(Nat.sub_le _ _).trans s.high,?_,by have := s.main; omega,?_⟩
  · apply s.low.trans
    rw [show 4*(i+1)*r^30 = 4*i*r^30+4*r^30 by ring]
    omega
  · have h : 2*d^30 ≤ a*(2*r^30) := by
      exact (Nat.mul_le_mul_left 2 f).trans (Nat.le_mul_of_pos_left _ ha)
    apply (Nat.add_le_add s.tail h).trans
    exact le_of_eq (by ring)

theorem Sizes.room (s : Sizes r a i H K) (hr : 32 ≤ r) (hd : d ≤ r)
    (h : i ≤ 6*r^7) (ha : 2*d^30 ≤ a) :
    10*d^30 ≤ H ∧ d^30*(H+(d^30)^2) ≤ K := by
  have ri : 1 ≤ r := by omega
  have d' := Nat.pow_le_pow_left hd 30
  have h₁ : 4*i*r^30 ≤ 24*r^37 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h))
    exact le_of_eq (by ring)
  have h₂ := grow ri (by decide : 30 ≤ 37)
  have h₃ := grow ri (by decide : 39 ≤ 200)
  have h₄ : 34*r^37 ≤ r^39 := by
    rw [show 39 = 2+37 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  constructor
  · have := s.low; omega
  have q : (d^30)^2 ≤ r^200 :=
    (Nat.pow_le_pow_left d' 2).trans (by rw [← pow_mul]; exact grow ri (by decide))
  calc
    _ ≤ d^30*(r^200+r^200) := Nat.mul_le_mul_left _ (Nat.add_le_add s.high q)
    _ = 2*d^30*r^200 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ha).trans s.main

theorem approx_near {x y : ℕ} (hr : 1 ≤ r) (p : x*r^3 ≤ y*r^3+y)
    (q : y*r^3 ≤ x*r^3+y) : near r x y := by
  have h : (0:ℝ) < r := by positivity
  have t : (x:ℝ)*r^3 ≤ (y:ℝ)*r^3+y := by exact_mod_cast p
  have u : (y:ℝ)*r^3 ≤ (x:ℝ)*r^3+y := by exact_mod_cast q
  unfold near
  constructor <;> field_simp <;> linarith

theorem Sizes.exit (s : Sizes r a i H K) (hr : 32 ≤ r) (h : i ≤ 6*r^7) :
    near r H ((r:ℝ)^200) ∧ near r K (a*(r:ℝ)^200) := by
  have ri : 1 ≤ r := by omega
  have t : (4*i*r^30)*r^3 ≤ r^200 := by
    calc
      _ ≤ 4*(6*r^7)*r^30*r^3 := by gcongr
      _ = 24*r^40 := by ring
      _ ≤ _ := absorb ri (by omega) (by decide)
  have u : (2*i*r^30)*r^3 ≤ r^200 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))).trans t
  have t₁ : near r H ((r^200:ℕ):ℝ) := by
    apply approx_near ri
    · exact (Nat.mul_le_mul_right _ s.high).trans (by omega)
    apply (Nat.mul_le_mul_right _ s.low).trans
    rw [add_mul]
    exact Nat.add_le_add_left t _
  have t₂ : near r K ((a*r^200:ℕ):ℝ) := by
    apply approx_near ri
    · apply (Nat.mul_le_mul_right _ s.tail).trans
      rw [mul_assoc, add_mul, mul_add]
      nlinarith [Nat.mul_le_mul_left a u]
    exact (Nat.mul_le_mul_right _ s.main).trans (by omega)
  push_cast at t₁ t₂
  exact ⟨t₁,t₂⟩

end BorderRank.Steering.Clock
