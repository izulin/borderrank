import BorderRank.FlowStep
import BorderRank.FlowControl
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

theorem advance : Advance := by
  intro s g l x α C v h n r hp hx u hl hh hv
  change 0 < Calendar.χ (stage l g α C v x) at hv
  have ht : 1 ≤ stage l g α C v x := by
    by_contra q
    simp [Calendar.χ,q] at hv
  let Y := offset g.z α x
  have p : s.O 6402 (skew g.z Y) :=
    ((B.scalar 10).left u.size).up.dom ((skew_le g Y).trans (le_abs_self _))
  let k := l.M n r 1/l.M n r 0
  let dj := l.data n r
  have reg := u.regular p
  obtain ⟨d,hd,hb,run⟩ := control s g Y k h (dj.A (skew g.z Y)) (-dj.p.val)
    hp (offset_total g _ _) ((le_abs_self _).trans u.size.abs) reg.kp.le u.ratio hl hh
    reg.A.up reg.base.neg.up
  refine ⟨d,hd,hb,?_⟩
  intro ε μ he ep est up F _ follow
  have z := run x ε μ he (u.eps ep) est
  have q := z.pay reg hx up hl
  have ma : μ.expect (fun y => l.potential g.z α C v x +
      bill s g dj k h Y x y / (10^20*(stage l g α C v x)^2)) ≤ μ.expect F := by
    refine Law.mono_on (both z.path up) ?_
    intro y e
    obtain ⟨⟨a,b,c,f,i⟩,le⟩ := e
    refine (path (Y:=Y) rfl u ht hx le a b c f i h).trans
      (follow y le ((le_abs_self _).trans i.abs) ?_)
    rw [offset_eq g α x y,radius_eq]
    exact ((a.sum c).up (j:=4000)).abs.trans' (le_of_eq
      (congrArg abs (show dist g.z Y + (shiftR g.z Y (stepShape g.z x y) +
        dist g.z (stepShape g.z x y)) - dist g.z Y = _ by ring)))
  rw [Law.expect_add,Law.expect_const,Law.expect_div] at ma
  exact le_trans (le_add_of_nonneg_right (div_nonneg q (by positivity))) ma
end BorderRank.Tripod.Capped.Rect.HeatFlow
