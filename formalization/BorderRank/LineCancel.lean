import BorderRank.LineDirection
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
namespace Lens
variable (a : Lens k u (atPoint H x) s v)
  (est : Estimates k H γ (velocity u k (atPoint H x)) x μ)
include a est

theorem cancel (i : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y) *
      (1-lin (vel u k (atPoint H x)) (atPoint H x) (atPoint H y)))| ≤
        10*poly k^13*v := by
  let V := vel u k (atPoint H x)
  let d (i) (y) := dx i (atPoint H x) (atPoint H y)
  have t : |μ.expect (d i)-span k*V i| ≤ poly k^4*v := (est.mean _).trans a.tol
  have b (j : Bool) :
      |V j*(μ.expect (fun y => d i y*d j y) - (if i=j then span k else 0))| ≤
        4*poly k^13*v := by
    rw [abs_mul]
    exact (mul_le_mul (a.coord j) (cross_bound a.toLarge a.ok est i j) (abs_nonneg _)
      (mul_pos (poly_pos _) a.pos).le).trans_eq (by ring)
  have r : μ.expect (fun y => dx i (atPoint H x) (atPoint H y) *
      (1-lin V (atPoint H x) (atPoint H y))) = μ.expect (d i) -
      (V true*μ.expect (fun y => d i y*d true y)+V false*μ.expect (fun y => d i y*d false y)) := by
    rw [← Law.expect_mul,← Law.expect_mul,← Law.expect_add,← Law.expect_sub]
    congr 1; funext y
    simp only [lin,d,Fintype.sum_bool];ring
  rw [r,abs_le]
  have e := mul_le_mul_of_nonneg_right (pmono k (by decide : 4 ≤ 13)) a.pos.le
  have p := abs_le.mp (b true)
  have q := abs_le.mp (b false)
  cases i <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] at p q <;>
    constructor <;> linarith only [p,q,abs_le.mp t,e,mul_pos (pow_pos (poly_pos k) 13) a.pos]

theorem linearMean (c : Close k s m (atPoint H x)) :
    let r := gradK s m (atPoint H x)
    let b := vel u k (atPoint H x)
    |μ.expect (fun y => (lin r (atPoint H x) (atPoint H y)-lin b (atPoint H x) (atPoint H y))*
      (1-lin b (atPoint H x) (atPoint H y)))| ≤ 40*poly k^14*v^2 := by
  intro r b
  let f i y := dx i (atPoint H x) (atPoint H y)*(1-lin b (atPoint H x) (atPoint H y))
  have t (i) : |(r i-b i)*μ.expect (f i)| ≤ 20*poly k^14*v^2 := by
    have e : |r i-b i| ≤ 2*poly k*v :=
      (abs_sub _ _).trans ((add_le_add (a.grad c i) (a.coord i)).trans_eq (by ring))
    rw [abs_mul]
    exact (mul_le_mul e (a.cancel est i) (abs_nonneg _)
      (by have := a.pos;have := poly_pos k;positivity)).trans_eq (by ring)
  have e : ∀ y, (lin r (atPoint H x) (atPoint H y)-lin b (atPoint H x) (atPoint H y))*
      (1-lin b (atPoint H x) (atPoint H y)) =
        (r true-b true)*f true y+(r false-b false)*f false y := by
    intro y;simp only [lin,Fintype.sum_bool,f];ring
  simp_rw [e]
  rw [Law.expect_add,Law.expect_mul,Law.expect_mul,abs_le]
  constructor <;> linarith only [abs_le.mp (t true),abs_le.mp (t false)]
end Lens
end BorderRank.Exceptional.Line
