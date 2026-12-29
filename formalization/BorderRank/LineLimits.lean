import BorderRank.LineBounds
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
theorem remBig (h : Large k) (hs : smooth k ≤ s) (c : Close k s m X)
    (l : ‖Y-X‖ ≤ poly k*span k) :
    |rem k s m X Y| ≤ poly k^90 * (G s m X/s) := by
  have p := positive hs
  have g := G_pos p m X
  have a := mul_le_mul_of_nonneg_left (quadLocal h hs c l) g.le
  rw [← abs_of_pos g,← abs_mul] at a
  have t : 1+poly k^80 ≤ poly k^90 := by
    linarith only [one_le_pow₀ (n:=80) (poly_ge k),pmul h.big
      (by norm_num : (2:ℝ) ≤ 10^40) (by decide : 80 < 90)]
  have q := remClose h hs c l
  rw [abs_of_pos g,show G s m X * (poly k^80/s) = poly k^80*(G s m X/s) by ring] at a
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp q,abs_le.mp a,
    mul_le_mul_of_nonneg_right t (div_pos g p).le]

theorem remFar (h : Large k) (hs : smooth k ≤ s) (c : ¬Close k s m X)
    (l : ‖Y-X‖ ≤ poly k*span k) :
    |rem k s m X Y| ≤ budget k s m X := by
  have p := positive hs
  have g := G_pos p m X
  let w := exp (-(1000*poly k))*G (2*s) m X
  have wp : 0 < w := mul_pos (exp_pos _) (G_pos (by positivity) _ _)
  have i (j : Bool) : |G1 j s m X*dx j X Y| ≤ w*poly k^31 := by
    rw [abs_mul]
    exact mul_le_mul (by unfold w;linarith only [g,distant h hs c j]) (jump h l j)
      (abs_nonneg _) wp.le
  have z : 2+2*poly k^31 ≤ poly k^40 := by
    linarith only [one_le_pow₀ (n:=31) (poly_ge k),
      pmul h.big (by norm_num : (4:ℝ) ≤ 10^40) (by decide : 31 < 40)]
  have a : G s m X ≤ w := by
    unfold w;linarith only [distant h hs c true,abs_nonneg (G1 true s m X)]
  have b : G (s-span k) m Y ≤ w := far h hs l c
  rw [rem,Fintype.sum_bool,budget,mul_assoc _ (exp _)]
  change _ ≤ _ + poly k^40*w
  rw [abs_le]
  constructor <;> linarith only [a,b,g,G_pos (step_time h hs) m Y,
    div_pos g p,abs_le.mp (i true),abs_le.mp (i false),mul_le_mul_of_nonneg_right z wp.le]

theorem budget_low (hs : smooth k ≤ s) :
    G s m X / s ≤ budget k s m X := by
  have p := positive hs
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (G_pos (by positivity) ..).le)

theorem remAny (h : Large k) (hs : smooth k ≤ s)
    (l : ‖Y-X‖ ≤ poly k*span k) :
    |rem k s m X Y| ≤ poly k^90 * budget k s m X := by
  by_cases c : Close k s m X
  · exact (remBig h hs c l).trans (mul_le_mul_of_nonneg_left (budget_low hs) (by positivity))
  have i := remFar h hs c l
  exact i.trans (le_mul_of_one_le_left ((abs_nonneg _).trans i) (one_le_pow₀ (poly_ge _)))
end BorderRank.Exceptional.Line
