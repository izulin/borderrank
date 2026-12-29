import BorderRank.FlowChanges
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

theorem fraction {b d : ℝ} (h : 0 < d) (p : 0 < v)
    (hi : s.O (-6399) (v/d)) (a : s.O (-2300) (x/v-1))
    (c : s.O (-2300) (b/d-1)) :
    s.B v (-8600) (x^2/b-v^2/d) := by
  have y := (almost c).2
  have z := (le_div_iff₀ h).mp y
  have bp : 0 < b := by linarith
  have u : s.O 1 (d/b) :=
    B.scalar _ (by rw [abs_of_pos (by positivity),div_le_iff₀ bp];linarith)
  have e := ((a.left ((almost a).1.sum (B.scalar 1))).diff c).left u
  apply ((e.left hi).left (B.self p.le)).up.eq
  field_simp;ring

namespace Region
variable (w : Region s l r n)
include w

theorem fee_err (b : n ≤ u) (hu : s.O 760 ((u:ℝ)-n)) :
    s.B (l.M n r 1) (-7990) (l.S u 0 n r - (l.M n r 1)^2/l.M n r 0) := by
  have a := w.band hu
  have pos : 0 < (l.F u).M 0 r := by
    rw [a.at_time]
    have q := (almost (w.nearM (j:=0) (by decide) hu (same _ _ _))).2
    exact lt_of_lt_of_le (by have := w.Mp 0;positivity : (0:ℝ) < 1/2*l.M n r 0)
      ((le_div_iff₀ (w.Mp 0)).mp q)
  have f := (l.F u).accurate l.terms w.low pos
  rw [a.at_time,a.at_time] at f
  have aa : s.B (l.M n r 1) (-8000) (l.S u 0 u r-l.M u r 1 ^2/l.M u r 0) := by
    unfold Calendar.S;rw [sub_self];exact f.trans w.approx
  have g := fraction (w.Mp 0) (w.Mp 1) w.ratio (w.nearM (by decide : 1 ≤ 1) hu (same _ _ _))
    (w.nearM (by decide : 0 ≤ 1) hu (same _ _ _))
  have d := w.Stime0 b hu le_rfl
  exact ((aa.sum g).diff d).up.eq (by ring)

end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
