import BorderRank.FlowTotals
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

variable {L c : ℝ}
namespace Region
variable (w : Region s l r n)
include w

theorem gjmodel (p : Kick s L c ((m:ℝ)-n)) :
    Jet.Models s (l.weight n r) (l.gj n r) (l.M m (r+(L+c)) 0) L c ((m:ℝ)-n) := by
  simp only [Calendar.M,pow_zero,mul_one,Calendar.gj,Calendar.weight]
  apply Jet.Models.finite
  intro i hi
  have v := ((w.win hi).g p).mul (l.fee i)
  rwa [abs_of_pos (w.fee i hi),show l.T n i - ((m:ℝ)-n) = l.T m i by unfold Calendar.T;ring] at v

theorem ejmodel (p : Kick s L c ((m:ℝ)-n)) :
    Jet.Models s (3*l.weight n r) (l.ej n r) (l.e m (r+(L+c))) L c ((m:ℝ)-n) := by
  rw [Calendar.e,Calendar.ej,Calendar.weight,mul_sum]
  apply Jet.Models.finite
  intro i hi
  have v := ((w.win hi).e p).mul (l.fee i)
  rwa [abs_of_pos (w.fee i hi),show l.T n i - ((m:ℝ)-n) = l.T m i by unfold Calendar.T;ring,
    mul_left_comm (l.fee i) 3] at v

theorem gjtm : s.B (l.M n r 1) 254 (l.gj n r).tm := by
  have h : Kick s 0 0 ((n:ℝ)-n) := ⟨B.of_pos le_rfl (s.pp _).le,
    B.of_pos le_rfl (s.pp _).le,same _ _ _⟩
  exact (w.gjmodel h).tm.grow w.wgt

theorem ejtm : s.B (l.M n r 1) 255 (l.ej n r).tm := by
  have h : Kick s 0 0 ((n:ℝ)-n) := ⟨B.of_pos le_rfl (s.pp _).le,
    B.of_pos le_rfl (s.pp _).le,same _ _ _⟩
  exact (w.ejmodel h).tm.grow ((B.scalar 3).left w.wgt)
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
