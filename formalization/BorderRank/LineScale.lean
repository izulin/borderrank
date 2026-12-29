import BorderRank.LineAverage
import BorderRank.ExceptionalSpeed
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
structure Lens (k : ℕ) (u : Mix ℕ) (X : Pt) (s v : ℝ) : Prop extends Large k where
  ok : Active k u
  lo : smooth k ≤ s
  hi : s ≤ M k
  pos : 0 < v
  eqn : v^2 = ratio u k X + 1/s

namespace Lens
variable (a : Lens k u X s v)
def q (a : Lens k u X s v) : Scale := ⟨poly k,a.big⟩
include a
omit a in
theorem rate : 0 ≤ ratio u k X :=
  div_nonneg (u.rate_nonneg (smooth_pos _).le X) (u.positive (smooth_pos _).le X).le

theorem lower : 1/s ≤ v^2 := by rw [a.eqn];exact le_add_of_nonneg_left rate
theorem main : 1/M k ≤ v^2 := (one_div_le_one_div_of_le (positive a.lo) a.hi).trans a.lower
theorem small : a.q.O (-3190) v := by
  have d := u.positive (smooth_pos k).le X
  have p := poly_pos k
  have h : ratio u k X ≤ 1/smooth k := by
    rw [ratio,div_le_div_iff₀ d (smooth_pos _),one_mul]
    exact a.ok.rate_bound (smooth_pos _).le X
  have t : v^2 ≤ 2/smooth k := by
    rw [a.eqn,show (2:ℝ)/smooth k=1/smooth k + 1/smooth k by ring]
    exact add_le_add h (one_div_le_one_div_of_le (smooth_pos _) a.lo)
  apply B.of_pos a.pos.le
  apply le_of_sq_le_sq _ (a.q.pp _).le
  rw [sq (a.q.p _),a.q.product]
  have e : a.q.p (-3190 + -3190) = (poly k ^ 6380)⁻¹ := by
    change (poly k)^(-(6380:ℕ):ℤ) = _
    rw [zpow_neg,zpow_natCast]
  rw [e,← one_div]
  apply t.trans
  rw [div_le_div_iff₀ (smooth_pos _) (pow_pos p _),one_mul]
  exact pmul a.big (by norm_num) (by decide : 6380 < 6400)

theorem eps_bound : eps k ≤ v^2 := by
  apply le_trans _ a.main
  rw [le_div_iff₀ (M_pos _)]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by decide : (49:ℕ) ≠ 0)) (eps_pos k).le).trans a.toLarge.eps_high

theorem speed : ‖velocity u k X‖ ≤ poly k*v := by
  have d := u.positive (smooth_pos k).le X
  have r := u.floor (smooth_pos k).le X
  rw [a.ok.base] at r
  have de : dust k/u.raw (smooth k) X ≤ 1/M k := by
    rw [div_le_div_iff₀ d (M_pos _),one_mul]
    refine le_trans ?_ r
    refine (mul_le_mul_of_nonneg_left (exp_main _) (dust_pos k).le).trans ?_
    rw [dust,← exp_add,floor,exp_le_exp];linarith [poly_pos k]
  apply le_of_sq_le_sq _ (mul_pos (poly_pos _) a.pos).le
  rw [mul_pow]
  have e := a.ok.speed a.toLarge X
  have val : ratio u k X ≤ v^2 := by
    rw [a.eqn];exact le_add_of_nonneg_right (one_div_pos.mpr (positive a.lo)).le
  have b : 1000*poly k + 1 ≤ poly k^2 := by
    nlinarith only [a.big]
  linarith only [e,de,a.main,mul_le_mul_of_nonneg_right b (sq_nonneg v),
    mul_le_mul_of_nonneg_left val (by have := poly_pos k;positivity : 0 ≤ 1000*poly k)]

theorem coord (i : Bool) : |Gauss.X i (velocity u k X)| ≤ poly k*v := by
  apply le_trans _ a.speed
  rw [Prod.norm_def]
  cases i
  · exact le_max_right _ _
  exact le_max_left _ _
theorem grad (c : Close k s m X) (i : Bool) : |drift i s m X| ≤ poly k*v := by
  have p := positive a.lo
  have h : 1/√s ≤ v := by
    apply le_of_sq_le_sq _ a.pos.le
    rw [div_pow,sq_sqrt p.le,one_pow];exact a.lower
  apply (slope_le a.lo c i).trans
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left h (poly_pos _).le
end Lens
end BorderRank.Exceptional.Line
