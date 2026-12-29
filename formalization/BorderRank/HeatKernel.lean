import BorderRank.HeatTaylor
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {v X Y m n a r L c w : ℝ}

/-- Log change of R^n exp(-ar/T) / T^m at R=B+r, time T.
X=1/T. For n=0 take Y=0, otherwise Y=1/R. -/
def stepLog (m n a r X Y L c w : ℝ) :=
  n*log (1+(L+c)*Y) - m*log (1+ -(w*X)) -
    a*((L+c)+r*X*w)*X/(1+ -(w*X))
def dr (n a X Y : ℝ) := n*Y-a*X
def dt (m a r X : ℝ) := (m-a*r*X)*X
def drr (n a X Y : ℝ) := dr n a X Y ^2 - n*Y^2

structure Kick (s : Scale) (L c w : ℝ) : Prop where
  lin : s.O 3960 L
  quad : s.O 1520 c
  time : s.O 760 w

structure Param (s : Scale) (v m n a r X Y : ℝ) : Prop where
  t : s.B v 0 X
  rad : s.B v 0 Y
  low : s.O (-6290) v
  index : s.O 1 m
  radial : s.O 1 n
  spatial : s.O 1 a
  size : s.O 6400 r

namespace Param
variable (p : Param s v m n a r X Y) (k : Kick s L c w)
include p

theorem slope : s.B v 4 (dr n a X Y) :=
  (p.radial.left p.rad).sub (p.spatial.left p.t)

theorem clock : s.B v 120 (dt m a r X) :=
  (p.index.diff ((p.spatial.left p.size).left (p.t.erase p.low))).left p.t |>.up

theorem curvature : s.B v (-6270) (drr n a X Y) := by
  unfold drr
  rw [pow_two,pow_two]
  exact (p.slope.right (p.slope.erase p.low)).sub
    (p.radial.left (p.rad.right (p.rad.erase p.low)))

include k
theorem spatialLog :
    s.B v (-480) (n*log (1+(L+c)*Y) - (n*Y*(L+c)-n*Y^2*L^2/2)) := by
  have h := (k.lin.sum k.quad).left p.rad
  have b := (h.up (j:=4000)).log p.low
  have a₁ := (k.lin.sum k.lin).sum k.quad
  have t := (k.quad.left p.rad).right (a₁.left (p.rad.erase p.low))
  have e := (p.radial.left b).diff (((B.scalar (1/2)).left p.radial).left t)
  exact (e.up).eq (by ring)

theorem temporalLog :
    s.B v (-480) (m*log (1+ -(w*X)) + m*X*w) := by
  have h := ((k.time.left p.t).neg.up (j:=800)).logLinear p.low
  exact ((p.index.left h).up).eq (by ring)

theorem transport :
    s.B v (-480) (a*((L+c)+r*X*w)*X/(1+ -(w*X)) - a*((L+c)+r*X*w)*X) := by
  have U := k.time.left (p.t.erase p.low)
  have h := U.short
  have e : 1/2 ≤ 1+ -(w*X) := by linarith [abs_le.mp h]
  have H : s.O 1 (1/(1+ -(w*X))) := by
    apply B.scalar
    rw [abs_of_pos (by exact div_pos one_pos (by linarith)),div_le_iff₀ (by linarith)]
    linarith
  have t := (k.lin.sum k.quad).sum ((p.size.left (p.t.erase p.low)).left k.time)
  have t' := ((p.spatial.left t).left p.t).right (U.left H)
  exact (t'.up).eq (by have : 0 < 1+ -(w*X) := by linarith
                       generalize he : 1 + -(w*X) = D at this ⊢
                       field_simp
                       rw [← he]
                       ring)

theorem logTaylor :
    s.B v (-450) (stepLog m n a r X Y L c w -
        (dr n a X Y*(L+c)+dt m a r X*w - n*Y^2*L^2/2)) := by
  have h := ((p.spatialLog k).diff (p.temporalLog k)).diff (p.transport k)
  exact (h.up).eq (by unfold stepLog dr dt; ring)

theorem firstError :
    s.B v 1660 (stepLog m n a r X Y L c w - dr n a X Y*L) := by
  have h := (p.slope.right k.quad).sum (p.clock.right k.time)
  have b := (p.radial.left ((p.rad.right (p.rad.erase p.low)).right k.lin.sq)).right
    (B.scalar (1/2))
  exact (((p.logTaylor k).sum (h.diff b)).up).eq (by ring)

theorem expansion :
    s.B v (-410) (exp (stepLog m n a r X Y L c w) -
      (1+dr n a X Y*(L+c)+dt m a r X*w + drr n a X Y*L^2/2)) := by
  have u := p.firstError k
  have l := p.slope.right k.lin
  have h : s.B v 4000 (stepLog m n a r X Y L c w) :=
    ((u.sum l).up).eq (by ring)
  have a₁ := h.exp p.low
  have a₂ := (u.right ((h.sum l).erase p.low)).right (B.scalar (1/2))
  exact (((a₁.sum (p.logTaylor k)).sum a₂).up).eq (by unfold drr;ring)

theorem firstOrder :
    s.B v 1680 (exp (stepLog m n a r X Y L c w) - 1 - dr n a X Y*L) := by
  have u := (p.slope.right k.quad).sum (p.clock.right k.time)
  have t := (p.curvature.right k.lin.sq).right (B.scalar (1/2))
  exact (((p.expansion k).sum (u.sum t)).up).eq (by ring)
end Param
end BorderRank.Tripod.Capped.Heat
