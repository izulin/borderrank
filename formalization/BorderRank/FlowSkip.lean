import BorderRank.FlowCost
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

namespace Region
variable (w : Region s l r n)
include w

theorem finish (ht : s.O 760 ((m:ℝ)-n)) : m ≤ l.endAt := by
  obtain ⟨i,hi⟩ := w.nn
  have h := (w.band ht).tp hi
  unfold Calendar.T at h
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith [w.endAt i hi])

theorem skip {d : ℤ} (b : n ≤ m) (ht : s.O 760 ((m:ℝ)-n))
    (f : ∀ u : ℕ, n ≤ u → s.O 760 ((u:ℝ)-n) →
      s.B (l.M n r 1) d (l.S u j n r-k)) :
    s.B (l.M n r 1) (d+760) (l.P m j n r-l.P n j n r+k*((m:ℝ)-n)) := by
  have e (u) (hu : u ∈ Ico n m) : s.B (l.M n r 1) d (l.S u j n r-k) := by
    obtain ⟨p,q⟩ := mem_Ico.mp hu
    exact f u p (around ht (Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_le.mpr p,Nat.cast_le.mpr q.le⟩)))
  have hh := B.finite _ e
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub b,sum_sub_distrib,sum_const,
    nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub b] at hh
  have u := (ht.left (B.self (s:=s) (w.Mp 1).le))
  have y := (hh.grow u).neg
  have i : ∑ u ∈ Ico n m, l.S u j n r + l.P m j n r = l.P n j n r :=
    sum_Ico_consecutive _ b (w.finish ht)
  rw [← i]
  exact y.eq (by ring)

theorem skip1 (b : n ≤ m) (ht : s.O 760 ((m:ℝ)-n)) :
    s.B (l.M n r 1) (-12034) (l.P m 1 n r-l.P n 1 n r) := by
  have e := w.skip (j:=1) (k:=0) (d:=-12794) b ht (fun u hu _ => by
    rw [sub_zero]
    exact (w.Slocal (j:=1) (by decide) (same _ _ _) (same _ _ _) w.low (Nat.cast_le.mpr hu)).up)
  exact e.eq (by ring)

theorem skip2 (b : n ≤ m) (ht : s.O 760 ((m:ℝ)-n)) :
    s.B (l.M n r 1) (-18432) (l.P m 2 n r-l.P n 2 n r) := by
  have e := w.skip (j:=2) (k:=0) (d:=-19192) b ht (fun u hu _ => by
    rw [sub_zero]
    exact (w.Slocal (j:=2) (by decide) (same _ _ _) (same _ _ _) w.low (Nat.cast_le.mpr hu)).up)
  exact e.eq (by ring)

end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
