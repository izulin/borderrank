import BorderRank.ExceptionalDeadline
import BorderRank.ExceptionalAxisCore

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Axis
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {v : Pt}
  {x : Position} {μ : Steering.Law Position}


variable (w : Window k a R c U H (1,γ) t)
include w

theorem aim_zero (β : ℝ) (j : ℕ) :
    (aimAt H (target (start k a (1,γ)) t) (logs (1,β) j)).2 = 0 := by
  let u := target (start k a (1,γ)) t - logs (1,β) j
  have hz := iso w
  have hu : u 2 = u 1 := by norm_num [u,Stop.target,Stop.start,logs,vec]
  have hs : side (z H) 2 = side (z H) 1 := by
    norm_num [side,Fin.reduceAdd,hz,mul_comm,mul_assoc,mul_left_comm]
  have he : proj (z H) u 2 = proj (z H) u 1 := by
    norm_num [proj,Fin.reduceAdd,hu,hz,hs]
  have hh : coordinate (z H) first 2 = coordinate (z H) first 1 := by
    norm_num [coordinate,first,Move.unit,proj,hz]
  change (proj (z H) u 1-coordinate (z H) first 1-
    (proj (z H) u 2-coordinate (z H) first 2))/q H = 0
  rw [he,hh,sub_self,zero_div]

theorem metric (u : Triple) (hu : total u = 0) :
    (u 0 / p H)^2 + ((u 1-u 2) / q H)^2 = 2*radial (z H) u := by
  have h₀ := z_pos H 0
  have h₁ := z_pos H 1
  have ht := mass_total w
  rw [div_pow,div_pow,p_sq,q_sq,ht,radial,iso w]
  unfold total at hu
  field_simp
  grind

theorem distance (u e : Triple) (x : Position) :
    (dx true (aimAt H u e) (atPoint H x))^2 + (dx false (aimAt H u e) (atPoint H x))^2 =
      2*radial (z H) (lag H u e x) := by
  rw [← metric w _ (total_lag w.patch u e x)]
  have h₁ : dx true (aimAt H u e) (atPoint H x) = lag H u e x 0 / p H := by
    simp only [dx,X,ite_true,aimAt,atPoint,axes,Pi.sub_apply,lag,p]
    ring
  have h₂ : dx false (aimAt H u e) (atPoint H x) = (lag H u e x 1-lag H u e x 2) / q H := by
    simp only [dx,X,Bool.false_eq_true,ite_false,aimAt,atPoint,axes,Pi.sub_apply,lag,q]
    ring
  rw [h₁,h₂]
end Axis
end BorderRank.Exceptional.Line
