import BorderRank.FlowGeometry
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat.Scale Steering GoodPath
open Heat (Scale Jet Kick)
open Shape (Direction)
variable {s : Scale} {d : Data} {k h α C a v : ℝ} {l : Calendar}
  {g : Direction} {x y : Position} {μ : Law Position}

def bill (s : Scale) (g : Direction) (d : Data) (k h : ℝ) (Y : Triple)
    (x y : Position) :=
  let X := stepShape g.z x y
  let a := skew g.z Y
  reward s k (mark g.z Y X (stepPrice g.z h x y) (d.A a) (-d.p.val))
    (d.tail a (shiftR g.z Y X) (dist g.z X) (shiftA g.z Y X) (skew g.z X) (period g x y))
namespace Motion
variable {Y : Triple} (reg : Regular s d (dist g.z Y) (skew g.z Y) k)
  (z : Motion s μ g x Y k h (d.A (skew g.z Y)) (-d.p.val))
  (hx : 0 ≤ depth g.z x) (up : μ.All (fun y => depth g.z x ≤ depth g.z y))
include reg z hx up

theorem mean :
    s.B k 500 (μ.expect (fun y =>
      let X := stepShape g.z x y
      d.tail (skew g.z Y) (shiftR g.z Y X) (dist g.z X)
        (shiftA g.z Y X) (skew g.z X) (period g x y)) - h*d.rate (dist g.z Y) (skew g.z Y)) := by
  have f := reg.A.right z.radial
  have e := reg.base.right z.angle
  have a := reg.D.right (clockMean (s:=s) hx up z.time)
  have t := reg.E.right z.sq
  have u := reg.F.right z.cross
  simp only [Data.tail,Law.expect_add,Law.expect_sub,Law.expect_mul]
  exact ((((f.diff e).sum a).sum t).sum u).up.eq (by unfold Data.rate;ring)

theorem pay (t : s.p 740 ≤ h) :
    0 ≤ μ.expect (bill s g d k h Y x) := by
  have i := z.mean reg hx up
  have u := (abs_le.mp i.le).1
  have e := z.work
  have f : s.p 638 ≤ h*s.p (-102) := by
    exact (show s.p 638 = s.p 740 * s.p (-102) by rw [s.product];norm_num).trans_le
      (mul_le_mul_of_nonneg_right t (s.pp _).le)
  have a : s.p 500+s.p 610+s.p 100 ≤ s.p 638 := by
    linarith only [s.pp 610,s.grow 610,s.mono (show (610:ℤ)+1 ≤ 638 by decide),
      s.mono (show (500:ℤ) ≤ 610 by decide),s.mono (show (100:ℤ) ≤ 610 by decide)]
  have l := mul_le_mul_of_nonneg_right (a.trans f) reg.kp.le
  have h₀ := mul_le_mul_of_nonneg_left reg.balance ((s.pp _).le.trans t)
  unfold bill reward
  simp only [Law.expect_add,Law.expect_sub,Law.expect_mul,Law.expect_const] at u e ⊢
  linarith only [l,u,e,h₀]
end Motion
end BorderRank.Tripod.Capped.Rect.HeatFlow
