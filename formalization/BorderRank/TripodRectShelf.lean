import BorderRank.TripodRectFamily

/-! A rectangular family of capacities. Every leg pays only a constant price for its own slack. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def sep (U : ℝ) := 8*U+48
def excess (U : ℝ) := exp (8*U+40)

theorem price_goal (h : Arms) (Λ D α : ℝ) :
    Walk.price h (goal h Λ D α) = Λ + 6*h.A*D + 4*(h.X+h.Y+h.Z) := by
  have u := h.center
  unfold score at u
  norm_num [Walk.price,goal,axis,dimRate,Walk.rho]
  linear_combination Λ*u + 2*(-α+D)*h.tX + 2*(α/2+D)*h.uY + 2*(α/2+D)*h.vZ

namespace Frame
variable (f : Frame g h L w B₀ C d)
include f

theorem dimRate_lower (j : Leg) : 2*g.c ≤ dimRate h j := by
  have a := g.lower j
  rw [f.leg,Walk.z] at a
  have b := mul_le_of_le_one_right (Walk.rho_pos h j).le (Walk.rho_lt h j).le
  unfold dimRate
  linarith [g.pos]

theorem goal_nonneg (kpt : Saved L B₀ C d J M H S) (hΛ : Λ = (8+w)*M+w*J)
    (ha : 0 ≤ α) (ha' : α ≤ √(M:ℝ)) (j : Leg) :
    0 ≤ goal h Λ (width L B₀ C*d) α j := by
  have h₁ : L^2 ≤ M := by
    apply le_trans _ (f.start_many kpt)
    unfold budget maxK
    linarith only [f.cap,f.base,pow_le_pow_right₀ f.cap (show 2 ≤ 4 by decide),sq_nonneg L]
  have h₂ : L ≤ √(M:ℝ) := (le_sqrt f.pos.le (by positivity)).mpr h₁
  have h₃ : √(M:ℝ) ≤ g.c*M := by
    linarith only [mul_le_mul_of_nonneg_right
      (f.low.trans (mul_le_mul_of_nonneg_right h₂ g.pos.le)) (sqrt_nonneg (M:ℝ)),
      congrArg (fun t => g.c*t) (sq_sqrt (Nat.cast_nonneg (α:=ℝ) M))]
  have h₄ : 2*g.c*M ≤ dimRate h j*Λ :=
    mul_le_mul (f.dimRate_lower j) (by
      linarith only [hΛ, Nat.cast_nonneg (α:=ℝ) M,mul_nonneg f.fast.le (Nat.cast_nonneg (α:=ℝ) M),
        mul_nonneg f.fast.le (Nat.cast_nonneg (α:=ℝ) J)]) (by positivity) (dimRate_pos h j).le
  have h₅ : -α ≤ α*axis j + width L B₀ C*d := by
    have hu := one_le_mul_of_one_le_of_one_le f.width_ge f.scale
    unfold axis
    split <;> linarith
  unfold goal
  linarith only [h₃,h₄,ha',mul_le_mul_of_nonneg_left h₅ (Walk.rho_pos h j).le,
    mul_le_mul_of_nonneg_right (Walk.rho_lt h j).le ha]

theorem price_limit (hk : ∀ j, 0 ≤ goal h Λ (width L B₀ C*d) α j) :
    Walk.cost h (Walk.roundCap (goal h Λ (width L B₀ C*d) α)) ≤
      excess (width L B₀ C)*(exp (Λ-5)/2) := by
  apply (Walk.roundCap_cost h hk).trans
  rw [excess,← exp_log (by norm_num : (0:ℝ) < 2),← exp_sub,← exp_add,exp_le_exp,price_goal,exp_log (by norm_num : (0:ℝ)<2)]
  linarith only [h.length_le,half_upper,f.width_ge,
    congrArg (fun t => width L B₀ C*t) f.unit]

theorem grow {i : Leg} {p : ℝ} (hi : i ≠ 0) (hp : 0 < p) (hp' : p ≤ 2)
    (he : Walk.rho h i*p = h.A)
    (hk : 0 ≤ goal h Λ (width L B₀ C*d) α i) :
    16*excess (width L B₀ C) * (Walk.roundCap (goal h Λ (width L B₀ C*d) α) i:ℝ)^p ≤
      (Walk.roundCap (goal h Λ (width L B₀ C*d) (α+sep (width L B₀ C)*d)) i:ℝ)^p := by
  let U := width L B₀ C
  let l := goal h Λ (U*d) α
  let r := goal h Λ (U*d) (α+sep U*d)
  have heq : r i*p = l i*p+sep U := by
    simp only [r,l,goal,axis,hi,ite_false]
    linear_combination (sep U*d)*he + sep U*f.unit
  have hd : log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num
    linarith [half_upper]
  change 16*excess U*(Walk.roundCap l i:ℝ)^p ≤ (Walk.roundCap r i:ℝ)^p
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (ceil_exp hk) hp.le)
    (by unfold excess; positivity : 0 ≤ 16 * excess U)).trans
  apply le_trans _ (rpow_le_rpow (exp_pos _).le (Nat.le_ceil (exp (r i))) hp.le)
  change 16*excess U * exp (l i+1)^p ≤ exp (r i)^p
  rw [← exp_mul,← exp_mul,excess,← exp_log (by norm_num : (0:ℝ)<16),← exp_add,← exp_add,exp_le_exp]
  unfold sep at heq
  linarith only [heq,hd,hp']

end Frame
end BorderRank.Tripod.Capped.Rect
