import BorderRank.AllShapes
import BorderRank.ExceptionalCompletion
import BorderRank.TripodRectPolicy
import BorderRank.TripodRectFunding

/-! Price credit can pay for a residual matrix product on either side of the triangle boundary. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def Fill (L U : ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K] (g : Direction) (h : Arms), g.z = Walk.z h →
    1 ≤ L*g.c → h.t ≤ 3*h.A → ∀ (t r d : ℝ) (v : Triple), 0 ≤ r → U*(1+r) ≤ t →
      1 ≤ d → h.A*d = 1 → d^2 ≤ t →
      ‖v‖ ≤ r+2 → total v = 0 →
      let y := t • side g.z + Steering.gain g.z v
      Stop.Pos y ∧ (br (Stop.product K y):ℝ) ≤ exp (U*(1+log (t/d^2)+r^2/t)) * exp t

theorem coarse_price {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b ≤ curve a b c := by
  have u := coord_dim hc ha hb
  rw [show curve c a b = curve a b c by unfold curve;ring] at u
  linarith only [u,mul_nonneg (show 0 ≤ curve a b c by unfold curve; positivity)
    (sq_nonneg (coord c a b))]

def Crude (L U : ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K], ∀ y, Stop.Pos y → (∀ i j, y i ≤ L*y j) →
    (br (Stop.product K y):ℝ) ≤ U*exp (Stop.W y)*(1+√(Stop.W y-(y 1+y 2)))

theorem coarse_bound (L : ℝ) (hl : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧ Crude.{u} L C := by
  obtain ⟨C,hC,h⟩ := rect_log Frame.Shape.threshold.{u} L hl
  refine ⟨C,hC,?_⟩
  intro F _ _ y p q
  have one (a b c : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (ca : c ≤ a) (cb : c ≤ b)
      (ab : a ≤ L*b) (ba : b ≤ L*a) (pair : y 1+y 2 ≤ a+b) :
      (Edge.shapeRank F a b c:ℝ) ≤ C*exp (curve a b c)*(1+√(curve a b c-(y 1+y 2))) := by
    have h₁ := h (F:=F) a b c pc.le ca cb ab ba
    dsimp only at h₁
    let V := if a*b < c*(a+b) then curve a b c else a+b
    have h₂ : V ≤ curve a b c := by unfold V;split; exact le_rfl;exact coarse_price pa pb pc
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) hC.le)
      (add_le_add le_rfl (sqrt_le_sqrt (by linarith : V-(a+b) ≤ curve a b c-(y 1+y 2))))
      (by positivity) (by positivity))
  have rotate (a b c : ℝ) : Edge.shapeRank F a b c = Edge.shapeRank F b c a := by
    have u := rotate_eq F 1 ⌈exp a⌉₊ ⌈exp b⌉₊ ⌈exp c⌉₊
    rw [br_one,br_one] at u
    exact u.symm
  change (Edge.shapeRank F (y 1) (y 2) (y 0):ℝ) ≤ _
  rcases le_total (y 0) (y 1) with a|a
  · rcases le_total (y 0) (y 2) with b|b
    · rw [show Stop.W y = curve (y 1) (y 2) (y 0) by unfold Stop.W curve;ring]
      exact one _ _ _ (p 1) (p 2) (p 0) a b (q _ _) (q _ _) (by linarith)
    rw [rotate,rotate]
    exact one _ _ _ (p 0) (p 1) (p 2) b (b.trans a) (q _ _) (q _ _) (by linarith)
  rcases le_total (y 1) (y 2) with b|b
  · rw [rotate,show Stop.W y = curve (y 2) (y 0) (y 1) by unfold Stop.W curve;ring]
    exact one _ _ _ (p 2) (p 0) (p 1) b a (q _ _) (q _ _) (by linarith)
  rw [rotate,rotate]
  exact one _ _ _ (p 0) (p 1) (p 2) (b.trans a) b (q _ _) (q _ _) (by linarith)

theorem gain_price (e : g.z = Walk.z h) {v : Triple} (hv : total v = 0) :
    Stop.rate h (Steering.gain g.z v) = 0 := by
  unfold Stop.rate Walk.price
  simp only [gain_legs e hv]
  norm_num [Walk.rho]
  unfold total at hv
  linear_combination 2*h.A*hv + 2*v 0*h.tX + 2*v 1*h.uY + 2*v 2*h.vZ

theorem rate_add (h : Arms) (x y : Triple) :
    Stop.rate h (x+y) = Stop.rate h x + Stop.rate h y := by
  have he := Stop.rate_sub h (x+y) y
  rw [add_sub_cancel_right] at he
  linarith

theorem side_low (g : Direction) (hl : 1 ≤ L) (hg : 1 ≤ L*g.c) (j : Leg) :
    1 ≤ L^2*side g.z j := by
  have he (i : Leg) : 1 ≤ L*g.z i := by
    linarith only [hg,mul_le_mul_of_nonneg_left (g.lower i) (show 0 ≤ L by linarith)]
  have u := one_le_mul_of_one_le_of_one_le (he (j+1)) (he (j+2))
  unfold side
  linarith

end BorderRank.Tripod.Capped.Rect
