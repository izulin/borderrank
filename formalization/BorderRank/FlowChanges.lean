import BorderRank.FlowDeriv
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

theorem band_time (b : n ≤ m) (h : t ∈ Set.uIcc (n:ℝ) (m:ℝ)) : n ≤ t ∧ t ≤ m := by
  rwa [Set.uIcc_of_le (Nat.cast_le.mpr b),Set.mem_Icc] at h

namespace Region
variable (w : Region s l r n)
include w

theorem Stime0 (b : n ≤ m) (ht : s.O 760 (t-n)) (hm : t ≤ m) :
    s.B (l.M n r 1) (-12029) (l.S m 0 t r-l.S m 0 n r) := by
  apply (diffBound ht (fun z hz => l.S_time 0 r
    (show z ≤ m from by rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,
      (Nat.cast_le.mpr b : (n:ℝ) ≤ m)])) (i:=-12789) (v:=l.M n r 1) ?_)
  intro z hz
  have le : z ≤ m := by
    rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,(Nat.cast_le.mpr b : (n:ℝ) ≤ m)]
  have u := w.Slocal (j:=1) (by decide) (around ht hz) (same _ _ _) w.low le
  have v := w.Slocal (j:=2) (by decide) (around ht hz) (same _ _ _) w.low le
  exact ((B.scalar (-(((0:ℕ):ℝ)+3))).left u).sub (w.size.left v)

theorem Ptime0 (b : n ≤ m) (ht : s.O 760 (t-n)) (hm : t ≤ m) :
    s.B (l.M n r 1) (-5631) (l.P m 0 t r-l.P m 0 n r) := by
  apply (diffBound ht (fun z hz => l.P_time 0 r
    (show z ≤ m from by rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,
      (Nat.cast_le.mpr b : (n:ℝ) ≤ m)])) (i:=-6391) (v:=l.M n r 1) ?_)
  intro z hz
  have le : z ≤ m := by
    rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,(Nat.cast_le.mpr b : (n:ℝ) ≤ m)]
  have u := w.Plocal (j:=1) (by decide) (around ht hz) (same _ _ _) w.low le
  have v := w.Plocal (j:=2) (by decide) (around ht hz) (same _ _ _) w.low le
  exact ((B.scalar (-(((0:ℕ):ℝ)+3))).left u).sub (w.size.left v)

theorem Ptime1 (b : n ≤ m) (ht : s.O 760 (t-n)) (hm : t ≤ m) :
    s.B (l.M n r 1) (-12029) (l.P m 1 t r-l.P m 1 n r) := by
  apply (diffBound ht (fun z hz => l.P_time 1 r
    (show z ≤ m from by rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,
      (Nat.cast_le.mpr b : (n:ℝ) ≤ m)])) (i:=-12789) (v:=l.M n r 1) ?_)
  intro z hz
  have le : z ≤ m := by
    rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,(Nat.cast_le.mpr b : (n:ℝ) ≤ m)]
  have u := w.Plocal (j:=2) (by decide) (around ht hz) (same _ _ _) w.low le
  have v := w.Plocal (j:=3) (by decide) (around ht hz) (same _ _ _) w.low le
  exact ((B.scalar (-(((1:ℕ):ℝ)+3))).left u).sub (w.size.left v)

theorem Ptime2 (b : n ≤ m) (ht : s.O 760 (t-n)) (hm : t ≤ m) :
    s.B (l.M n r 1) (-18427) (l.P m 2 t r-l.P m 2 n r) := by
  apply (diffBound ht (fun z hz => l.P_time 2 r
    (show z ≤ m from by rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,
      (Nat.cast_le.mpr b : (n:ℝ) ≤ m)])) (i:=-19187) (v:=l.M n r 1) ?_)
  intro z hz
  have le : z ≤ m := by
    rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.2,(Nat.cast_le.mpr b : (n:ℝ) ≤ m)]
  have u := w.Plocal (j:=3) (by decide) (around ht hz) (same _ _ _) w.low le
  have v := w.Plocal (j:=4) (by decide) (around ht hz) (same _ _ _) w.low le
  exact ((B.scalar (-(((2:ℕ):ℝ)+3))).left u).sub (w.size.left v)

theorem Ptime (b : n ≤ m) (ht : s.O 760 ((m:ℝ)-n)) :
    s.B (l.M n r 1) (-11200) (l.P m 0 m r-l.P m 0 n r-
      (-3*l.P m 1 n r-r*l.P m 2 n r)*((m:ℝ)-n)) := by
  refine (lineBound ht (fun z hz => l.P_time 0 r (band_time b hz).2)
    (i:=-12000) ?_).up
  intro z hz
  have y := (band_time b hz).2
  have a := (B.scalar (-3)).left (w.Ptime1 b (around ht hz) y)
  have d := w.size.left (w.Ptime2 b (around ht hz) y)
  exact (a.diff d).up.eq (by push_cast;ring)

theorem space (ht : s.O 760 ((m:ℝ)-n)) (hx : s.O 4000 (x-r)) (hz : 0 ≤ x) :
    s.B (l.M n r 1) (-7100)
      (l.P m 0 m x-l.P m 0 m r-l.P m 1 m r*(x-r)-l.P m 2 m r*(x-r)^2/2) := by
  refine (secondBound hx (fun z _ => l.P_space 0 z (le_refl (m:ℝ)))
    (fun z _ => l.P_space 1 z (le_refl (m:ℝ)))
    (fun z _ => l.P_space 2 z (le_refl (m:ℝ))) (i:=-19100) ?_).up
  intro z h
  exact (w.Plocal (j:=3) (by decide) ht (around hx h)
    (by rcases Set.mem_uIcc.mp h with e|e <;> linarith [w.low,e.1]) le_rfl).up
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
