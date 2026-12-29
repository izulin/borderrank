import BorderRank.ExceptionalCount

/-! # A uniform tangent estimate for all three orientations -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering
universe u
variable {K : Type u} [Field K] {h : Arms} {x y : Triple}

def W (x : Triple) := curve (x 0) (x 1) (x 2)
def pairs (x : Triple) (i : Leg) := x (i+1)*x (i+2)
def totalPair (x : Triple) := x 0*x 1 + x 0*x 2 + x 1*x 2
def mass (x : Triple) (i : Leg) := pairs x i/totalPair x
def Pos (x : Triple) := ∀ i, 0 < x i

theorem Pos.pair (p : Pos x) (i : Leg) : 0 < pairs x i := mul_pos (p _) (p _)
theorem Pos.total (p : Pos x) : 0 < totalPair x :=
  add_pos (add_pos (mul_pos (p _) (p _)) (mul_pos (p _) (p _))) (mul_pos (p _) (p _))
theorem Pos.weight (p : Pos x) (i : Leg) : 0 < mass x i := div_pos (p.pair _) p.total
theorem Pos.price (p : Pos x) : 0 < W x :=
  div_pos (sq_pos_of_pos p.total) (mul_pos (mul_pos (mul_pos (by norm_num) (p _)) (p _)) (p _))
theorem pairs_sum (x : Triple) : pairs x 0 + pairs x 1 + pairs x 2 = totalPair x := by
  norm_num [pairs,totalPair,Fin.add_def];ring

theorem Pos.mass_sum (p : Pos x) : mass x 0 + mass x 1 + mass x 2 = 1 := by
  unfold mass
  rw [← add_div,← add_div,pairs_sum,div_self p.total.ne']

theorem Pos.mass_le (p : Pos x) (i : Leg) : mass x i ≤ 1 := by
  rcases leg_cases i with rfl|rfl|rfl <;> linarith [p.mass_sum,p.weight 0,p.weight 1,p.weight 2]

theorem Pos.log_side (p : Pos x) (i : Leg) : side (mass x) i * W x = x i := by
  have A := p 0
  have B := p 1
  have C := p 2
  rcases leg_cases i with rfl|rfl|rfl <;>
    norm_num [side,mass,pairs,totalPair,W,curve,Fin.add_def] <;> field_simp

theorem Pos.log_dim (p : Pos x) (i : Leg) :
    W x * (1-(1-2*mass x i)^2) = legs x i := by
  have e (j) := p.log_side j
  have s := p.mass_sum
  have u : ∀ a b c T : ℝ, a+b+c=1 →
      T*(1-(1-2*a)^2) = 4*c*a*T + 4*a*b*T := by
    intro a b c T e
    linear_combination -4*a*T*e
  rcases leg_cases i with rfl|rfl|rfl
  · change _ = x 1 + x 2
    rw [← e 1,← e 2]
    exact u _ _ _ _ s
  · change _ = x 2 + x 0
    rw [← e 2,← e 0]
    exact u _ _ _ _ (show mass x 1 + mass x 2 + mass x 0 = 1 by linarith)
  · change _ = x 1 + x 0
    rw [add_comm (x 1),← e 0,← e 1]
    exact u _ _ _ _ (show mass x 2 + mass x 0 + mass x 1 = 1 by linarith)

theorem tangent_identity (p : Pos x) (h : Arms) :
    W x - rate h x =
      4*W x*(h.X*(mass x 0-z h 0)^2+h.Y*(mass x 1-z h 1)^2+h.Z*(mass x 2-z h 2)^2) := by
  have u := price_square h.Xpos h.Ypos h.Zpos
    (show (1-2*mass x 0)+(1-2*mass x 1)+(1-2*mass x 2)=1 by linarith [p.mass_sum])
  rw [h.unit] at u
  unfold score at u
  unfold rate Walk.price
  rw [← p.log_dim 0,← p.log_dim 1,← p.log_dim 2]
  norm_num [z,rho,Arms.t,Arms.u,Arms.v,Arms.A]
  linear_combination W x * u

theorem tangent (p : Pos x) (h : Arms) {e : ℝ}
    (he : ∀ i, |mass x i-z h i| ≤ e) :
    W x ≤ rate h x + 5*W x*e^2 := by
  have u (i) : (mass x i-z h i)^2 ≤ e^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (he i) 2)
  have m : h.X*(mass x 0-z h 0)^2+h.Y*(mass x 1-z h 1)^2+h.Z*(mass x 2-z h 2)^2 ≤
      9/8*e^2 := by
    linarith only [mul_le_mul_of_nonneg_left (u 0) h.Xpos.le,
      mul_le_mul_of_nonneg_left (u 1) h.Ypos.le,mul_le_mul_of_nonneg_left (u 2) h.Zpos.le,
      mul_le_mul_of_nonneg_right h.length_le (sq_nonneg e)]
  linarith only [tangent_identity p h,mul_le_mul_of_nonneg_left m p.price.le,
    mul_nonneg p.price.le (sq_nonneg e)]

theorem contact (p : Pos x) (e : ∀ i, mass x i < 1/2) :
    ∃ h : Arms, z h = mass x ∧ rate h x = W x := by
  obtain ⟨h,ht,hu,hv⟩ := Tripod.realize
    (show 0 < 1-2*mass x 0 by linarith [e 0]) (show 0 < 1-2*mass x 1 by linarith [e 1])
    (show 0 < 1-2*mass x 2 by linarith [e 2]) (by linarith [p.mass_sum])
  have eq : z h = mass x := by
    funext i
    rcases leg_cases i with rfl|rfl|rfl <;> norm_num [z,rho,ht,hu,hv]
  refine ⟨h,eq,?_⟩
  have i := tangent_identity p h
  rw [eq] at i
  simp at i
  linarith

def product (K : Type u) [Field K] (x : Triple) := wire K (roundCap x)

theorem lower (s : Contact K h) (x : Triple) : exp (rate h x) ≤ br (product K x) := by
  have b := cost_lower (x:=x) (w:=roundCap x) h (fun _ => Nat.le_ceil _)
  rw [wire_price s (roundCap_pos _)] at b
  exact b.trans (s.le_br _)

theorem price_le (G : Geometry K) (p : Pos x) (e : ∀ i, mass x i < 1/2) :
    exp (W x) ≤ br (product K x) := by
  obtain ⟨h,_,eq⟩ := contact p e
  rw [← eq]
  exact lower (G.point h) x

theorem upper (c : ℝ) :
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ {F : Type u} [Field F] [Infinite F], ∀ x : Triple, Pos x → (∀ i, 3*c ≤ mass x i) →
        (∀ i, mass x i ≤ 1/2) → 0 < c → M ≤ W x →
        (br (product F x):ℝ) ≤ C*exp (W x)*√(W x) := by
  obtain ⟨C,M,pC,pM,e⟩ := Steering.direction_upper.{u} c
  refine ⟨C,M,pC,pM,?_⟩
  intro F _ _ x p lo hi pc hm
  let g : GoodPath.Shape.Direction := ⟨mass x,c,pc,lo,hi,by rw [Fin.sum_univ_three]; exact p.mass_sum⟩
  have t := e (F:=F) g rfl _ hm
  simpa only [length,g,p.log_side,product,roundCap,Walk.wire] using t

end BorderRank.Exceptional.Stop
