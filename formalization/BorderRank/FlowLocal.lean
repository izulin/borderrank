import BorderRank.FlowRatio
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

theorem cancelB {i : ℤ} (hy : 0 < v) (b : s.B v i x) : s.O i (x/v) := by
  apply B.of_abs;rw [abs_div,abs_of_pos hy,div_le_iff₀ hy];exact b

namespace Region
variable (w : Region s l r n)
include w

theorem Mchange (hj : j ≤ 1) (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r)) :
    s.B (l.M n r j) (-2300) (l.M t x j-l.M n r j) := by
  unfold Calendar.M; rw [← sum_sub_distrib]
  apply B.finite
  intro i hi
  obtain ⟨hb,hc⟩ := w.gchange hi ht hx
  have m := w.time hi
  have o := (w.band ht).tp hi
  have g := G_pos m r
  have d := B.self (s:=s) (mul_pos (mul_pos (w.fee i hi) g)
    (pow_pos (inv_pos.mpr m) j)).le
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · apply (hb.left d).up.eq
    simp only [pow_zero]
    field_simp
  · have u := (hb.left (almost (hc.up (j:=-2300))).1).sum hc
    apply (u.left d).up.eq
    rw [pow_one,pow_one]
    field_simp;ring

theorem nearM (hj : j ≤ 1) (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r)) :
    s.O (-2300) (l.M t x j / l.M n r j-1) :=
  (cancelB (w.Mp j) (w.Mchange hj ht hx)).eq (by have := w.Mp j;field_simp)

theorem more (ht : s.O 760 (t-n)) (x : ℝ) (j : ℕ) :
    s.B (l.M t x j) (-6398) (l.M t x (j+1)) := by
  have a := w.band ht
  unfold B;rw [abs_of_nonneg (a.Mp _ _),Calendar.M,Calendar.M,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_succ,← mul_assoc,mul_comm (s.p _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (l.pos i hi) (G_pos (a.tp hi) x).le) (pow_nonneg (inv_pos.mpr (a.tp hi)).le _))
  exact (w.after hi ht).2.2.trans ((le_abs_self _).trans
    ((B.scalar 2).left (w.invT hi)).abs)

theorem extra (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r)) (j : ℕ) :
    s.B (l.M n r 1) (1-6398*j) (l.M t x (j+1)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact ((w.Mchange (j:=1) le_rfl ht hx).sum (B.self (s:=s) (w.Mp 1).le)).up.eq (by ring)
  | succ j ih =>
    rw [Nat.cast_succ,show (1:ℤ)-6398*(j+1:ℤ) = -6398 + (1-6398*j) by ring]
    exact (w.more ht _ _).grow ih
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
