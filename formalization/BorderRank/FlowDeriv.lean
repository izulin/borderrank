import BorderRank.FlowCalculus
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

namespace Calendar
def S (l : Calendar) (u j : ℕ) (t x : ℝ) := (l.F u).solution l.terms j (u-t) x

theorem S_time (l : Calendar) (j : ℕ) (x : ℝ) (b : t ≤ u) :
    HasDerivAt (fun t => l.S u j t x) (-((j:ℝ)+3)*l.S u (j+1) t x-x*l.S u (j+2) t x) t := by
  convert ((l.F u).temporal l.terms j (sub_nonneg.mpr b) x).comp t
    ((hasDerivAt_id' t).const_sub (u:ℝ)) using 1
  · rfl
  simp only [S];ring

theorem P_time (l : Calendar) (j : ℕ) (x : ℝ) (b : t ≤ m) :
    HasDerivAt (fun t => l.P m j t x) (-((j:ℝ)+3)*l.P m (j+1) t x-x*l.P m (j+2) t x) t := by
  unfold P
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact HasDerivAt.fun_sum (A:=fun u t => l.S u j t x) (fun u hu =>
    l.S_time j x (b.trans (Nat.cast_le.mpr (mem_Ico.mp hu).1)))

theorem P_space (l : Calendar) (j : ℕ) (x : ℝ) (b : t ≤ m) :
    HasDerivAt (l.P m j t) (l.P m (j+1) t x) x :=
  HasDerivAt.fun_sum (A:=fun u => l.S u j t) (fun u hu =>
    (l.F u).spatial l.terms j (sub_nonneg.mpr (b.trans (Nat.cast_le.mpr (mem_Ico.mp hu).1))) x)

theorem S_bound (h : l.active t) (j : ℕ) (hr : 0 ≤ r) (b : t ≤ u) :
    |l.S u j t r| ≤ Family.fac j * l.M t r (j+1+1) := by
  refine ((l.F u).bound l.terms j (sub_nonneg.mpr b) hr).trans
    (mul_le_mul_of_nonneg_left ?_ (Family.fac_pos _).le)
  unfold M
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (l.Fsub u) (fun i hi _ =>
    mul_nonneg (mul_nonneg (l.pos i hi) (G_pos (h.tp hi) r).le)
      (pow_nonneg (inv_pos.mpr (h.tp hi)).le _)))
  refine le_of_eq (sum_congr rfl (fun i _ => ?_))
  rw [show (l.F u).T i+(u-t) = l.T t i from show l.due i-u+(u-t) = l.due i-t by ring,
    show 2+j=j+1+1 by omega]
  rfl
end Calendar

theorem facB (s : Scale) (hj : j ≤ 5) : s.O 1 (Family.fac j) := by
  apply B.scalar;rw [abs_of_pos (Family.fac_pos j)]
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show j*(j+2) ≤ 5*(5+2) from Nat.mul_le_mul hj (by omega))).trans (by norm_num)
namespace Region
variable (w : Region s l r n)
include w

theorem Plocal (hj : j ≤ 5) (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r))
    (hz : 0 ≤ x) (b : t ≤ m) :
    s.B (l.M n r 1) (2-6398*j) (l.P m j t x) := by
  have e := (facB s hj).left (w.extra ht hx j)
  rw [show (1:ℤ)+(1-6398*j) = 2-6398*j by ring] at e
  exact e.dom ((Calendar.Pbound (w.band ht) _ hz b).trans (le_abs_self _))

theorem Slocal (hj : j ≤ 5) (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r))
    (hz : 0 ≤ x) (b : t ≤ m) :
    s.B (l.M n r 1) (2-6398*(j+1:ℤ)) (l.S m j t x) := by
  have e := (facB s hj).left (w.extra ht hx (j+1))
  rw [Nat.cast_succ,show (1:ℤ)+(1-6398*(j+1:ℤ)) = 2-6398*(j+1:ℤ) by ring] at e
  exact e.dom ((Calendar.S_bound (w.band ht) _ hz b).trans (le_abs_self _))

end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
