import BorderRank.FlowData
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

namespace Data
variable (d : Data)
def B (a : ℝ) := d.e.plus (d.p.mul a)
def A (a : ℝ) := (1/2+(d.B a).val)*d.g.lin-(d.B a).lin
def D (a : ℝ) := (1/2+(d.B a).val)*d.g.tm-(d.B a).tm
def E (a : ℝ) := (1/2+(d.B a).val)*d.g.quad/2-(d.B a).quad/2-
  (1/4+(d.B a).val)*d.g.lin^2+(d.B a).lin*d.g.lin
def F := d.p.val*d.g.lin-d.p.lin
def tail (a L c M b w : ℝ) := d.A a*c-d.p.val*b+d.D a*w+d.E a*L^2+d.F*(L*M)
def rate (r a : ℝ) := d.A a+d.D a+2*r*d.E a+2*a*d.F
end Data

namespace Regular
variable (u : Regular s d r a k)
include u

theorem balance :
    s.p (-102)*k ≤ d.rate r a+(-k^2*(r/2+a)-2*k*(d.A a*r+ -d.p.val*a)) := by
  refine le_trans (show s.p (-102)*k ≤ -d.e.gen r by linarith only [u.tax]) ?_
  dsimp only [Data.rate,Data.A,Data.D,Data.E,Data.F,Data.B,Jet.plus,Jet.mul,Jet.gen]
  have h := u.heat
  unfold Jet.gen at h
  rw [show d.g.tm = -(d.g.lin+r*d.g.quad) by linarith,
    show d.p.tm = -k^2-3*d.p.lin-r*d.p.quad by linarith [u.gain],u.slope]
  exact le_of_eq (by ring)

theorem sl : s.B k 0 d.g.lin := (B.self u.kp.le).neg.eq u.slope
theorem pt : s.B k (-6380) d.p.tm := by
  have e := ((B.self (s:=s) u.kp.le).right u.small)
  exact ((e.neg.diff ((B.scalar 3).left u.first)).diff (u.radius.left u.sec)).up.eq
    (by linarith [u.gain])
theorem val : s.O 20 (d.B a).val := u.fee.add ((u.angle.left u.base).erase u.small)
theorem firstB : s.B k 24 (d.B a).lin := u.lin.add (u.angle.left u.first)
theorem timeB : s.B k 258 (d.B a).tm := u.tm.add (u.angle.left u.pt)
theorem lastB : s.B k (-6360) (d.B a).quad := u.rr.add (u.angle.left u.sec)
theorem half : s.O 21 (1/2+(d.B a).val) := (B.scalar _).add u.val
theorem quarter : s.O 21 (1/4+(d.B a).val) := (B.scalar _).add u.val
theorem A : s.B k 26 (d.A a) := (u.half.left u.sl).sub u.firstB
theorem D : s.B k 280 (d.D a) := (u.half.left u.time).sub u.timeB
theorem E : s.B k (-6330) (d.E a) := by
  have m := u.sl.erase u.small
  have h := ((u.half.left u.quad).right (B.scalar (1/2))).diff
    (u.lastB.right (B.scalar (1/2)))
  exact ((h.diff (u.quarter.left (u.sl.right m))).sum (u.firstB.right m)).up.eq
    (by unfold Data.E;ring)
theorem F : s.B k (-6390) d.F := (u.base.right (u.sl.erase u.small)).sub u.first
theorem tail (t : Kick s L c w) (hm : s.O 3960 M) (hb : s.O 1520 b) :
    s.B k 1700 (d.tail a L c M b w) :=
  ((((u.A.right t.quad).diff (u.base.right hb)).sum (u.D.right t.time)).sum
    (u.E.right t.lin.sq)).add (u.F.right (t.lin.left hm))
end Regular
end BorderRank.Tripod.Capped.Rect.HeatFlow
