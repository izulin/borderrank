import BorderRank.LineResidual
import BorderRank.ExceptionalExpansion
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
theorem average_abs {P : Position → Prop} {f : Position → ℝ}
    (ha : μ.All P) (h : ∀ z, P z → |f z| ≤ v) : |μ.expect f| ≤ v := by
  rw [abs_le]
  constructor
  · rw [← μ.expect_const (-v)]
    exact Law.mono_on ha fun z hz => (abs_le.mp (h z hz)).1
  rw [← μ.expect_const v]
  exact Law.mono_on ha fun z hz => (abs_le.mp (h z hz)).2

theorem four {f : Bool → Bool → ℝ} (e : ∀ i j, |f i j| ≤ v) :
    |∑ i, ∑ j, f i j| ≤ 4*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => e i j))
  simp;linarith

theorem quadSize (hs : smooth k ≤ s) (c : Close k s m X)
    (F : Bool → Bool → ℝ) (_hv : 0 ≤ v) (hf : ∀ i j, |F i j| ≤ v) :
    |(∑ i, ∑ j, Hess i j s m X * F i j)/2| ≤ 4*poly k^2*v/s := by
  have p := positive hs
  have l (i j) : |Hess i j s m X * F i j| ≤ 2*poly k^2/s*v := by
    rw [abs_mul]
    exact mul_le_mul (Hess_le hs c i j) (hf i j) (abs_nonneg _) (by positivity)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right (four l) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem quadLocal (h : Large k) (hs : smooth k ≤ s) (c : Close k s m X)
    (l : ‖Y-X‖ ≤ poly k*span k) : |quadratic k s m X Y| ≤ poly k^80/s := by
  have a := poly_pos k
  have r (i j : Bool) :
      |dx i X Y*dx j X Y - if i=j then span k else 0| ≤ 2*poly k^62 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have e := mul_le_mul (jump h l i) (jump h l j) (abs_nonneg _) (by positivity)
    rw [← pow_add,show 31+31=(62:ℕ) by rfl] at e
    split
    · rw [abs_of_pos (span_pos _)]
      linarith only [e,h.span_high,pmono k (by decide : 30 ≤ 62)]
    rw [abs_zero]
    linarith only [e,pow_pos a 62]
  refine (quadSize hs c _ (by positivity) r).trans (div_le_div_of_nonneg_right ?_
    (positive hs).le)
  rw [show 4*poly k^2*(2*poly k^62)=8*poly k^64 by ring]
  exact pmul h.big (by norm_num) (by decide)

theorem remClose (h : Large k) (hs : smooth k ≤ s) (c : Close k s m X)
    (l : ‖Y-X‖ ≤ poly k*span k) :
    |rem k s m X Y - G s m X * quadratic k s m X Y| ≤ G s m X / s := by
  have p := positive hs
  have a := G_pos p m X
  have i : 1/(poly k^100*s) ≤ 1/s :=
    one_div_le_one_div_of_le p (le_mul_of_one_le_left p.le (one_le_pow₀ (poly_ge _)))
  have e := taylor h hs l c
  have q : rem k s m X Y - G s m X * quadratic k s m X Y =
      G (s-span k) m Y - G s m X * (1+linear s m X Y+quadratic k s m X Y) := by
    simp only [rem,linear,G1,Fintype.sum_bool];ring
  rw [q]
  exact e.trans ((mul_le_mul_of_nonneg_left i a.le).trans_eq (by ring))
end BorderRank.Exceptional.Line
