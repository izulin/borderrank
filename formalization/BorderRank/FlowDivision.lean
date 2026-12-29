import BorderRank.FlowIncrements
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat.Scale
open Heat (Scale Jet Kick)
variable {s : Scale} {d : Data} {r a k L c M b w g f p : ℝ}

theorem logRatio {x y u : ℝ} (e : s.O 20 u) (z : s.O (-6399) k)
    (a : s.B k 3962 x) (b : s.B k 3990 y) :
    s.B k 0 (log (1+x)/2-(u+y)/(1+x)+u-
      ((1/2+u)*x-y-(1/4+u)*x^2+y*x)) := by
  have c := a.erase z
  have h : 1/2 ≤ 1+x := by linarith [abs_le.mp c.short]
  have r : 0 < 1+x := by linarith
  have i : s.O 1 (1/(1+x)) := B.scalar _ (by rw [abs_of_pos (by positivity),div_le_iff₀ r];linarith)
  have t := ((a.up (j:=4000)).log z.up).right (B.scalar (1/2))
  have j := (((e.left a).diff b).right c.sq).right i
  apply (t.sum j).up.eq
  field_simp;ring

def shifted (d : Data) (a M b g f p : ℝ) :=
  log g/2-(f+(a+(M+b))*p)/g+(d.B a).val

namespace Regular
variable (u : Regular s d r a k)
include u

variable (j : Eval s d k L c w g f p) (t : Kick s L c w)
    (hm : s.O 3960 M) (hb : s.O 1520 b)
include j t hm hb
theorem approx :
    s.B k 60 (shifted d a M b g f p -
      (d.A a*L+ -d.p.val*M+d.tail a L c M b w)) := by
  have y := u.gsize j t
  have v := y.erase u.small
  have i := logRatio u.val u.small y (u.dsize j t hm hb)
  rw [show 1+(g-1)=g by ring] at i
  have gg := (u.pg j t).right (v.sum ((u.sl.right t.lin).erase u.small))
  have lg := ((u.feeError j t hm hb).right v).sum
    (((u.firstB.right t.lin).sum (u.base.right hm)).right ((u.pg j t).erase u.small))
  have z := ((i.sum (u.half.left j.main)).diff (u.point j t hm hb)).diff (u.quarter.left gg)
  apply (z.sum lg).up.eq
  unfold shifted
  dsimp only [Jet.atStep,Data.tail,Data.A,Data.D,Data.E,Data.F,linear,delta]
  rw [u.norm]
  ring

theorem fine : s.B k 1710 (shifted d a M b g f p-(d.A a*L+ -d.p.val*M)) :=
  ((u.approx j t hm hb).sum (u.tail t hm hb)).up.eq (by ring)
end Regular
end BorderRank.Tripod.Capped.Rect.HeatFlow
