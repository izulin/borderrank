import BorderRank.DensityFixed
import BorderRank.AllShapes
import BorderRank.TripodRectRay

/-! Compact control of the directional parameters, including vanishing slack. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w U : ℝ} {J M j r : ℕ}

def speed (a b c : ℝ) := curve a b c*log 2

def surplus (a b c : ℝ) := curve a b c-max (a+b) (max (b+c) (c+a))

def axes (a b c : ℝ) : Triple := fun i => if i=0 then c else if i=1 then a else b

def span (R : ℝ) := 100*R^4

structure Boxed (R a b c : ℝ) : Prop where
  interior : Exceptional.Interior a b c
  bound : 1 ≤ R
  ax : 1 ≤ R*a
  bx : 1 ≤ R*b
  cx : 1 ≤ R*c
  xa : a ≤ R
  xb : b ≤ R
  xc : c ≤ R

structure Sorted (R a b c : ℝ) : Prop extends Boxed R a b c where
  left : c ≤ a
  right : c ≤ b

theorem Boxed.rotate (p : Boxed R a b c) : Boxed R b c a :=
  ⟨p.interior.rotate,p.bound,p.bx,p.cx,p.ax,p.xb,p.xc,p.xa⟩

theorem span_ge (pr : 1 ≤ R) : R ≤ span R := by
  unfold span
  linarith [le_self_pow₀ pr (show 4 ≠ 0 by decide)]

theorem axes_price (a b c : ℝ) : Stop.W (axes a b c) = curve a b c := by
  norm_num [Stop.W,axes,curve]; ring

theorem rate_axes (a b c : ℝ) (h : Arms) :
    Stop.rate h (axes a b c) = h.X*(a+b)+h.Y*(b+c)+h.Z*(c+a) := by
  norm_num [Stop.rate,Walk.price,Stop.legs,axes,add_comm]

theorem axes_pos (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) : Stop.Pos (axes a b c) := by
  intro i
  unfold axes
  split_ifs <;> assumption

theorem axes_contact (p : Exceptional.Interior a b c) :
    ∃ h : Arms, Walk.z h = Stop.mass (axes a b c) ∧
      h.X*(a+b)+h.Y*(b+c)+h.Z*(c+a) = curve a b c := by
  obtain ⟨pa,pb,pc,ha,hb,hc⟩ := p
  have u := axes_pos pa pb pc
  have e (i : Fin 3) : Stop.mass (axes a b c) i < 1/2 := by
    rw [Stop.mass,div_lt_iff₀ u.total]
    fin_cases i <;> norm_num [Stop.pairs,Stop.totalPair,axes,Fin.reduceAdd] <;>
      linarith only [ha,hb,hc]
  obtain ⟨h,eq,hp⟩ := Stop.contact u e
  rw [axes_price,rate_axes] at hp
  exact ⟨h,eq,hp⟩

theorem tangent_axes (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (h : Arms) :
    h.X*(a+b)+h.Y*(b+c)+h.Z*(c+a) ≤ curve a b c := by
  have u := axes_pos pa pb pc
  have e := Stop.tangent_identity u h
  have hp := u.price
  rw [axes_price,rate_axes] at e
  rw [axes_price] at hp
  have hx := h.Xpos
  have hy := h.Ypos
  have hz := h.Zpos
  apply sub_nonneg.mp
  rw [e]
  positivity

namespace Sorted
variable (p : Sorted R a b c)
include p

theorem pos : 0 < a ∧ 0 < b ∧ 0 < c := ⟨p.interior.1,p.interior.2.1,p.interior.2.2.1⟩

theorem lo : 1/R ≤ c := by
  rw [div_le_iff₀ (by linarith [p.bound]), mul_comm]; exact p.cx

theorem maxeq : max (a+b) (max (b+c) (c+a)) = a+b :=
  max_eq_left (max_le (by linarith [p.left]) (by linarith [p.right]))

theorem active : a*b < c*(a+b) := p.interior.2.2.2.2.2

theorem positive : 0 < surplus a b c := by
  obtain ⟨h,_,_,_,e⟩ := strict_shape p.pos.2.2 p.left p.right (by linarith only [p.active])
  rw [surplus,p.maxeq]
  rw [show curve a b c = curve c a b by unfold curve;ring]
  rw [e]
  have ht := h.tpos
  obtain ⟨pa,pb,pc⟩ := p.pos
  unfold curve
  positivity

theorem omega_pos : 0 < curve a b c := by
  have h := p.positive
  rw [surplus,p.maxeq] at h
  linarith [p.pos.1,p.pos.2.1]

theorem omega_hi : curve a b c ≤ 3*R := by
  obtain ⟨h,_,e⟩ := axes_contact p.interior
  linarith only [e,mul_le_mul_of_nonneg_left (add_le_add p.xa p.xb) h.Xpos.le,
    mul_le_mul_of_nonneg_left (add_le_add p.xb p.xc) h.Ypos.le,
    mul_le_mul_of_nonneg_left (add_le_add p.xc p.xa) h.Zpos.le,
    mul_le_mul_of_nonneg_right h.length_le (show 0 ≤ R by linarith [p.bound]),p.bound]

theorem omega_low : 2 ≤ R*curve a b c := by
  have e := p.positive
  rw [surplus,p.maxeq] at e
  linarith only [p.ax,p.bx,mul_nonneg (show 0 ≤ R by linarith [p.bound]) e.le]

theorem speed_pos : 0 < speed a b c := mul_pos p.omega_pos (by linarith [half_lower])

theorem speed_high : speed a b c ≤ span R := by
  unfold speed span
  linarith only [p.omega_hi,mul_le_of_le_one_right p.omega_pos.le half_upper,p.bound,
    le_self_pow₀ p.bound (show 4 ≠ 0 by decide)]

theorem speed_low : 1 ≤ span R*speed a b c := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (span_ge p.bound) p.speed_pos.le)
  rw [speed,← mul_assoc]
  linarith only [mul_le_mul p.omega_low half_lower (by norm_num) (by linarith [p.omega_low])]

theorem mass_low (i : Fin 3) : 3*(1/span R) ≤ Stop.mass (axes a b c) i := by
  have pr : 0 < R := by linarith [p.bound]
  have hl (k : Fin 3) : 1/R ≤ axes a b c k := by
    unfold axes; split_ifs <;> first | exact p.lo | exact p.lo.trans p.left | exact p.lo.trans p.right
  have lo : (1/R)*(1/R) ≤ Stop.pairs (axes a b c) i :=
    mul_le_mul (hl _) (hl _) (by positivity) ((by positivity : 0 ≤ 1/R).trans (hl _))
  have hi : Stop.totalPair (axes a b c) ≤ 3*R^2 := by
    obtain ⟨pa,pb,pc⟩ := p.pos
    norm_num [Stop.totalPair,axes]
    linarith only [mul_le_mul p.xc p.xa pa.le pr.le,mul_le_mul p.xc p.xb pb.le pr.le,
      mul_le_mul p.xa p.xb pb.le pr.le]
  have h₁ := axes_pos p.pos.1 p.pos.2.1 p.pos.2.2
  apply le_trans _ (div_le_div₀ (h₁.pair _).le lo h₁.total hi)
  unfold span
  field_simp
  norm_num

end Sorted
end BorderRank.Tripod.Capped.Rect
