import BorderRank.TrackingMaterials

/-! The scalar label cost of a terminal product is cancelled by the
price of the missing factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {γ P Q H v u x y e : ℝ} {D d n m i : ℕ} {s : Terrain} {A : Arena}
    {F : Type u} [Field F]

def finalCost (Q : ℝ) (d : ℕ) := 2*Q*exp (d*10^12+2*10^13)

def supply (A : Arena) (D : ℕ) (P Q : ℝ) :=
  (2:ℝ)^A.L * A.r * ((D:ℝ)^100)^6 * exp (-P) / (10^12*Q)

theorem supply_pos (t : Tape A D) (P : ℝ) (hq : 0 < Q) : 0 < supply A D P Q := by
  have hp := t.pos
  have hr : 0 < A.r := by have := t.high;omega
  unfold supply
  positivity

theorem pay_bill (t : Tape A D) (hn : n ≤ A.L) (hq : 0 < Q)
    (hp : 0 ≤ u) (hs : v = u*exp (P-y))
    (hr : 0 < m) (hy : (m:ℝ) ≤ Q*exp (y-n*log 2))
    (a : Sizes) (z : Position) :
    validBill (state A D (supply A D P Q) 0 (n*A.r) (n*A.r) a z v)
      (2^(A.L-n)*(A.r/16)) m u := by
  have hu : 0 ≤ v := hs.symm ▸ mul_nonneg hp (exp_pos _).le
  have hm := Nat.mul_le_mul_right A.r hn
  have b := pow_le_pow_left₀ (by positivity)
    (show (D:ℝ)^100 ≤ 2*height D (n*A.r) by exact_mod_cast (t.height_bound hm).1) 6
  rw [mul_pow] at b
  have c := mul_le_mul (fraction_cost t.high) b (by positivity) (by positivity)
  let G := supply A D P Q
  have pg : 0 < G := supply_pos t P hq
  have d := (t.credit_bound hm pg.le 0).2
  refine ⟨hp,hr,?_⟩
  simp only [state]
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hy
    (mul_le_mul_of_nonneg_right d hu) (mul_nonneg (t.credit_bound hm pg.le 0).1 hu)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 25^3)).trans ?_
  rw [hs]
  have f : exp (y-n*log 2) * exp (-P) * exp (P-y) = 1/(2:ℝ)^n := by
    rw [← exp_add,← exp_add,show (y-n*log 2)+ -P+(P-y) = -(n*log 2) by ring,
      exp_neg,exp_nat_mul,exp_log (by norm_num),one_div]
  have a₁ : Q*exp (y-n*log 2)*(G*(u*exp (P-y)))*25^3 =
      (2:ℝ)^(A.L-n)*(A.r*((D:ℝ)^100)^6)*u*25^3/10^12 := by
    unfold G supply
    rw [show ∀ a b c d e f g : ℝ, a*b*(c*d/e*(f*g)) =
      a*c*f*(b*d*g)/e by intros;ring,f]
    rw [show (2:ℝ)^A.L=(2:ℝ)^(A.L-n)*2^n by rw [← pow_add,Nat.sub_add_cancel hn]]
    field_simp
  rw [a₁]
  have w := mul_le_mul_of_nonneg_left c
    (show 0 ≤ (2:ℝ)^(A.L-n)*u by positivity)
  linarith only [w,show 0 ≤ (2:ℝ)^(A.L-n)*(A.r*((D:ℝ)^100)^6)*u by positivity]

theorem payout (t : Tape A D) (hq : 0 < Q) (hD : Q ≤ D)
    (hs : u*exp (P-y) ≤ 1) (hl : y ≤ A.L*log 2) :
    u ≤ fee D (supply A D P Q) := by
  have e := exp_le_exp.mpr hl
  rw [exp_nat_mul,exp_log (by norm_num)] at e
  have a : u ≤ (2:ℝ)^A.L*exp (-P) := by
    apply le_of_mul_le_mul_right _ (exp_pos (P-y))
    rw [mul_assoc,← exp_add,show -P+(P-y)= -y by ring,exp_neg,← div_eq_mul_inv]
    exact hs.trans ((one_le_div (exp_pos y)).mpr e)
  have pd : (128:ℝ) ≤ D := by exact_mod_cast t.large
  have h : (10:ℝ)^12 ≤ ((D:ℝ)^100)^6 := by
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ D) 12).trans
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have d : Q ≤ A.r := by
    exact hD.trans (Nat.cast_le.mpr (t.rate ▸ Nat.le_self_pow (by decide : 4 ≠ 0) D))
  refine (a.trans ?_).trans (t.fee_le (supply_pos t P hq).le)
  unfold supply
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul d h (by norm_num) (by positivity))
    (show 0 ≤ (2:ℝ)^A.L*exp (-P) by positivity)]

end BorderRank.Tracking
