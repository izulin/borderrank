import BorderRank.ExceptionalAxisVariance

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Axis
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {v : Pt}
  {x : Position} {μ : Steering.Law Position}


def p (H : Arms) := √(2*z H 0*(1-z H 0))
def q (H : Arms) := √(4*z H 1)
def move (H : Arms) (v : Pt) : Triple := fun i =>
  if i=0 then p H*v.1/2 else if i=1 then (-p H*v.1+q H*v.2)/4
  else (-p H*v.1-q H*v.2)/4

theorem first_le (v : Pt) : |v.1| ≤ ‖v‖ := by
  change |v.1| ≤ max ‖v.1‖ ‖v.2‖
  rw [norm_eq_abs]
  exact le_max_left _ _

theorem second_le (v : Pt) : |v.2| ≤ ‖v‖ := by
  change |v.2| ≤ max ‖v.1‖ ‖v.2‖
  rw [norm_eq_abs (v.2)]
  exact le_max_right _ _

theorem move_total (H : Arms) (v : Pt) : total (move H v) = 0 := by
  norm_num [total,move]
  ring

theorem p_pos (H : Arms) : 0 < p H := by
  have h₁ := z_pos H 0
  have h₂ : 0 < 1-z H 0 := by unfold z;linarith [rho_pos H 0]
  unfold p
  positivity

theorem q_pos (H : Arms) : 0 < q H := by
  have h := z_pos H 1
  unfold q
  positivity

theorem p_sq (H : Arms) : p H^2 = 2*z H 0*(1-z H 0) := by
  have h₁ := z_pos H 0
  have h₂ : 0 < 1-z H 0 := by unfold z;linarith [rho_pos H 0]
  exact sq_sqrt (by positivity)

theorem q_sq (H : Arms) : q H^2 = 4*z H 1 := by
  have h := z_pos H 1
  exact sq_sqrt (by positivity)

theorem move_half (H : Arms) (v : Pt) : dot (move H v) (move H v) ≤ ‖v‖^2/2 := by
  have hp : p H^2 ≤ 1/2 := by rw [p_sq];linarith only [sq_nonneg (z H 0-1/2)]
  have hq : q H^2 ≤ 2 := by rw [q_sq,z];linarith only [rho_pos H 1]
  have u := pow_le_pow_left₀ (abs_nonneg _) (first_le v) 2
  have v' := pow_le_pow_left₀ (abs_nonneg _) (second_le v) 2
  rw [sq_abs] at u v'
  norm_num [dot,move]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg v.1),
    mul_le_mul_of_nonneg_right hq (sq_nonneg v.2),u,v',sq_nonneg ‖v‖]

theorem move_le (H : Arms) (v : Pt) : ‖move H v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have t := move_half H v
  have u := norm_square_bound (move H v)
  rw [Fin.sum_univ_three] at u
  unfold dot at t
  linarith only [t,u,sq_nonneg ‖v‖]

theorem dx_true (H : Arms) (x y : Position) :
    dx true (atPoint H x) (atPoint H y) = Rect.stepShape (z H) x y 0 / p H := by
  simp only [dx,X,ite_true,atPoint,axes,Pi.sub_apply,Rect.stepShape,p]
  ring

theorem dx_false (H : Arms) (x y : Position) :
    dx false (atPoint H x) (atPoint H y) =
      (Rect.stepShape (z H) x y 1-Rect.stepShape (z H) x y 2) / q H := by
  simp only [dx,X,Bool.false_eq_true,ite_false,atPoint,axes,Pi.sub_apply,Rect.stepShape,q]
  ring

variable (w : Window k a R c U H (1,γ) t)
include w

theorem iso : z H 2 = z H 1 := by
  rw [w.coeff]
  norm_num [Stop.mass,Stop.pairs,vec,Fin.reduceAdd]

theorem mass_total : 1-z H 0 = 2*z H 1 := by linarith only [z_sum H,iso w]

theorem p_low : c ≤ p H := by
  have h : c ≤ z H 0 := by linarith [w.patch.low 0,w.patch.pos]
  rw [p]
  apply le_sqrt (w.patch.pos.le) (by have := z_pos H 0;rw [mass_total w]; have := z_pos H 1; positivity) |>.mpr
  have h₁ : c ≤ 2*(1-z H 0) := by linarith [mass_total w,w.patch.low 1,w.patch.pos]
  linarith only [mul_le_mul h h₁ w.patch.pos.le (z_pos H 0).le]

theorem q_low : c ≤ q H := by
  rw [q,le_sqrt w.patch.pos.le (by linarith [z_pos H 1])]
  linarith only [w.patch.low 1,pow_le_of_le_one w.patch.pos.le
    (show c ≤ 1 by linarith [w.patch.small]) (show 2 ≠ 0 by decide),w.patch.pos]

theorem rate_eq : direction γ = z H 0 / (2*z H 1) := by
  have hg : 0 < γ := w.zone.vector 0
  rw [w.coeff]
  norm_num [Stop.mass,Stop.pairs,vec,totalPair,Fin.reduceAdd,direction]
  field_simp

theorem bill (v : Pt) : 4*dot (Rect.arm (z H)*move H v) (move H v) =
    energy (direction γ) v / 2 := by
  have hi := iso w
  have hs := mass_total w
  have p₀ := z_pos H 0
  have p₁ := z_pos H 1
  let u := prices (z H) 0
  let v' := prices (z H) 1
  have hu : u = (1-2*z H 0)/(4*z H 1*z H 1) := by
    norm_num [u,prices,side,hi]
  have hv : v' = 1/(4*z H 1) := by
    norm_num [v',prices,side,hi,Fin.reduceAdd]
    field_simp
    linarith
  have he : prices (z H) 2 = prices (z H) 1 := by
    norm_num [prices,side,Fin.reduceAdd,hi,mul_comm,mul_assoc,mul_left_comm]
  have eq : 4*dot (Rect.arm (z H)*move H v) (move H v) =
      (v'-u/4)*(p H)^2*v.1^2 + (u/4)*(q H)^2*v.2^2 := by
    norm_num [Rect.arm,dot,move,he,Fin.reduceAdd,u,v']
    ring
  rw [eq,hu,hv,p_sq,q_sq,energy,rate_eq w]
  field_simp
  ring_nf
  grind

end Axis
end BorderRank.Exceptional.Line
