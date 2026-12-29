import BorderRank.NetBundle

/-! # Joint convexity along simultaneous motions on the arms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real Finset Tripod Tripod.Cycle
open Rectangle (Twig)
open scoped Classical
variable {K R : Type} [Field K] [Fintype R] {d : R → ℕ}

theorem interpolate (h : Arms) (i : Fin 3) (x y t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (ut : t ≤ 1) :
    let z := (1-t)*x+t*y
    dist (positions h x x i) (positions h z z i) =
      t * dist (positions h x x i) (positions h y y i) ∧
    dist (positions h z z i) (positions h y y i) =
      (1-t) * dist (positions h x x i) (positions h y y i) := by
  intro z
  have p := (Bridge.marks_pos h i).le
  have q := sub_nonneg.mpr ut
  have r : 0 ≤ z := add_nonneg (mul_nonneg q hx.le) (mul_nonneg ht hy.le)
  have e : Bridge.marks h i*x - Bridge.marks h i*z =
      t*(Bridge.marks h i*x-Bridge.marks h i*y) := by unfold z; ring
  have f : Bridge.marks h i*z - Bridge.marks h i*y =
      (1-t)*(Bridge.marks h i*x-Bridge.marks h i*y) := by unfold z; ring
  simp only [Twig.dist_eq,positions,ite_true,Twig.radius,ite_self,
    max_eq_left (mul_nonneg p hx.le),max_eq_left (mul_nonneg p hy.le),
    max_eq_left (mul_nonneg p r),e,f,abs_mul,abs_of_nonneg ht,abs_of_nonneg q,and_self]

theorem convex (h : Arms) (a : Prices.Atlas K Twig) (D : Bundle K d)
    (x y : R → ℝ) (t : ℝ) (hx : Inside x) (hy : Inside y) (ht : 0 ≤ t) (ut : t ≤ 1) :
    (bundle h d D.I (mixSite t x y) (mixSite t x y)).cost a (array D) ≤
      (1-t)*(bundle h d D.I x x).cost a (array D)+t*(bundle h d D.I y y).cost a (array D) := by
  let B := bundle h d D.I x x
  let p (w : R → ℝ) : B.I → Twig := (bundle h d D.I w w).pos
  let z := mixSite t x y
  have along (i : B.I) :
      dist (p x i) (p z i) = t * dist (p x i) (p y i) ∧
      dist (p z i) (p y i) = (1-t) * dist (p x i) (p y i) := by
    change (Fin 3 × Option R) ⊕ Fin 3 at i
    rcases i with ⟨i,_|j⟩|i
    · exact interpolate h i 1 1 t zero_lt_one zero_lt_one ht ut |>.imp
        (by rw [show (1-t)*1+t*1=1 by ring]; exact id)
        (by rw [show (1-t)*1+t*1=1 by ring]; exact id)
    · exact interpolate h i (x j) (y j) t (hx j).1 (hy j).1 ht ut
    change dist (positions h 1 1 i) (positions h 1 1 i) = t * dist (positions h 1 1 i)
      (positions h 1 1 i) ∧ dist (positions h 1 1 i) (positions h 1 1 i) = (1-t) *
      dist (positions h 1 1 i) (positions h 1 1 i)
    simp
  exact a.chord (x:=p x) (y:=p y) (z:=p z) ht ut (fun i => (along i).1)
    (fun i => (along i).2) (Spectral.Tensor.ofRaw (B.repr (array D)))

end BorderRank.Net
