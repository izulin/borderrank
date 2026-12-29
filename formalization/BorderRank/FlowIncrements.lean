import BorderRank.FlowBalance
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

def delta (d : Data) (a M b f p : ℝ) := f+(a+(M+b))*p-(d.B a).val
def linear (d : Data) (a L M : ℝ) := (d.B a).lin*L+d.p.val*M

namespace Regular
variable (u : Regular s d r a k)
include u

variable (j : Eval s d k L c w g f p) (t : Kick s L c w)
    (hm : s.O 3960 M) (hb : s.O 1520 b)
include j t
theorem pg : s.B k 1570 (g-1-d.g.lin*L) := by
  have i := (u.sl.right t.quad).sum (u.time.right t.time)
  have e := (u.quad.right t.lin.sq).right (B.scalar (1/2))
  exact ((j.main.sum i).sum e).up.eq (by unfold Jet.atStep;rw [u.norm];ring)
theorem gsize : s.B k 3962 (g-1) :=
  ((u.pg j t).sum (u.sl.right t.lin)).up.eq (by ring)
theorem leftP : s.B k (-4800) (p-d.p.val-d.p.lin*L) := by
  have i := (u.first.right t.quad).sum (u.pt.right t.time)
  have e := (u.sec.right t.lin.sq).right (B.scalar (1/2))
  exact ((j.base.sum i).sum e).up.eq (by unfold Jet.atStep;ring)
theorem psize : s.B k (-2430) (p-d.p.val) :=
  ((u.leftP j t).sum (u.first.right t.lin)).up.eq (by ring)

include hm hb
theorem point :
    s.B k 20 (delta d a M b f p - ((d.B a).lin*(L+c)+(d.B a).tm*w+
      (d.B a).quad*L^2/2+d.p.val*(M+b)+d.p.lin*(L*M))) := by
  have i := j.fee.sum (u.angle.left j.base)
  have y := (hm.left (u.leftP j t)).sum (hb.left (u.psize j t))
  exact (i.sum y).up.eq (by
    dsimp only [Jet.atStep,delta,Data.B,Jet.plus,Jet.mul];ring)

theorem feeError : s.B k 1600 (delta d a M b f p-linear d a L M) := by
  have i := (u.firstB.right t.quad).sum (u.timeB.right t.time)
  have e := (u.lastB.right t.lin.sq).right (B.scalar (1/2))
  have y := (u.base.right hb).sum (u.first.right (t.lin.left hm))
  exact ((((u.point j t hm hb).sum i).sum e).sum y).up.eq (by unfold linear;ring)
theorem dsize : s.B k 3990 (delta d a M b f p) := by
  have h := (u.firstB.right t.lin).sum (u.base.right hm)
  exact ((u.feeError j t hm hb).sum h).up.eq (by unfold linear;ring)
end Regular
end BorderRank.Tripod.Capped.Rect.HeatFlow
