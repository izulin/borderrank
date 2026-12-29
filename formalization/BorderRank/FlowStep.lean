import BorderRank.FlowReward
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

theorem stepValue {r a M b L c : ℝ} {m n : ℕ}
    (u : Region s l r n) (p : s.O 6402 a)
    (le : n ≤ m) (t : Kick s L c ((m:ℝ)-n)) (hm : s.O 3960 M) (hb : s.O 1520 b)
    (hz : 0 ≤ r+(L+c)) (v price : ℝ) (hv : 1 ≤ v) :
    let d := l.data n r
    let J := price + d.A a*L + -d.p.val*M
    let gain := price+l.value m (r+(L+c)) (a+(M+b))-l.value n r a
    Calendar.χ v + reward s (l.M n r 1/l.M n r 0) J (d.tail a L c M b ((m:ℝ)-n)) /
      (10^20*v^2) ≤ Calendar.χ (v+gain/10^20) := by
  dsimp only
  have q := u.regular p
  have e := u.applyJets le t hz
  have high : 0 < l.M m (r+(L+c)) 0 := by
    exact sum_pos (fun i hi => mul_pos (mul_pos (u.fee i hi)
      (Heat.G_pos ((u.band t.time).tp hi) _)) (pow_pos (inv_pos.mpr ((u.band t.time).tp hi)) _)) u.nn
  rw [add_sub_assoc price,value_step u high]
  exact improve hv q.small ((q.approx e t hm hb).eq (by ring)) ((q.fine e t hm hb).eq (by ring))

def stage (l : Calendar) (g : Direction) (α C v : ℝ) (x : Position) :=
  (C+depth g.z x-v+l.value (tick g x) (dist g.z (offset g.z α x))
    (skew g.z (offset g.z α x)))/10^20

theorem path {Y : Triple} (hy : Y = offset g.z α x)
    (u : Region s l (dist g.z Y) (tick g x))
    (ht : 1 ≤ stage l g α C v x) (hx : 0 ≤ depth g.z x) (he : depth g.z x ≤ depth g.z y)
    (h₁ : s.O 3960 (shiftR g.z Y (stepShape g.z x y)))
    (h₂ : s.O 3960 (shiftA g.z Y (stepShape g.z x y)))
    (h₃ : s.O 1520 (dist g.z (stepShape g.z x y)))
    (h₄ : s.O 1520 (skew g.z (stepShape g.z x y)))
    (h₅ : s.O 759 (depth g.z y-depth g.z x)) (h : ℝ) :
    l.potential g.z α C v x +
      bill s g (l.data (tick g x) (dist g.z Y))
        (l.M (tick g x) (dist g.z Y) 1 / l.M (tick g x) (dist g.z Y) 0) h Y x y /
          (10^20*(stage l g α C v x)^2) ≤ l.potential g.z α C (v+h) y := by
  have tp : s.O 760 (period g x y) := by
    have a := B.scalar (s:=s) _ ((clockErr hx he).trans (by norm_num))
    exact (a.sum h₅).up.eq (by ring)
  have e : s.O 6402 (skew g.z Y) := by
    exact ((B.scalar 10).left u.size).up.dom ((skew_le g Y).trans (le_abs_self _))
  have mov := stepValue u e (m:=tick g y) (Nat.floor_mono he) ⟨h₁,h₃,tp⟩ h₂ h₄
    (by rw [← radius_eq];exact dist_nonneg g _) _ (stepPrice g.z h x y) ht
  refine mov.trans_eq (congrArg Calendar.χ ?_)
  change _ = stage l g α C (v+h) y
  unfold stage
  rw [offset_eq g α x y,← hy,radius_eq,angle_eq]
  simp only [stepPrice,depth,dot,Pi.sub_apply]
  ring
end BorderRank.Tripod.Capped.Rect.HeatFlow
