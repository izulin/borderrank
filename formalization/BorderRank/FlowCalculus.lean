import BorderRank.FlowLocal
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

theorem diffBound {i j : ℤ} {f d : ℝ → ℝ}
    (h : s.O j (x-r)) (a : ∀ z ∈ Set.uIcc r x, HasDerivAt f (d z) z)
    (b : ∀ z ∈ Set.uIcc r x, s.B v i (d z)) :
    s.B v (i+j) (f x-f r) := by
  have q := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (a y hy).hasDerivWithinAt)
    (fun y hy => show ‖d y‖ ≤ s.p i*v from by rw [Real.norm_eq_abs];exact b y hy)
    (convex_uIcc r x) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [norm_eq_abs,norm_eq_abs] at q
  exact q.trans (by
    rw [← s.product,mul_right_comm (s.p i) (s.p j)]
    exact mul_le_mul_of_nonneg_left h.abs (mul_nonneg (s.pp _).le (b r Set.left_mem_uIcc).nonneg))

theorem lineBound {i j : ℤ} {f d : ℝ → ℝ}
    (h : s.O j (x-r)) (a : ∀ z ∈ Set.uIcc r x, HasDerivAt f (d z) z)
    (b : ∀ z ∈ Set.uIcc r x, s.B v i (d z-k)) :
    s.B v (i+j) (f x-f r-k*(x-r)) := by
  have g (y) (hy : y ∈ Set.uIcc r x) :
      HasDerivAt (fun z => f z-k*z) (d y-k) y := by
    simpa using (a y hy).fun_sub ((hasDerivAt_id' y).const_mul k)
  exact (diffBound h g b).eq (by ring)

theorem secondBound {i j : ℤ} {f d e D : ℝ → ℝ}
    (h : s.O j (x-r)) (a : ∀ z ∈ Set.uIcc r x, HasDerivAt f (d z) z)
    (b : ∀ z ∈ Set.uIcc r x, HasDerivAt d (e z) z)
    (c : ∀ z ∈ Set.uIcc r x, HasDerivAt e (D z) z)
    (g : ∀ z ∈ Set.uIcc r x, s.B v i (D z)) :
    s.B v (i+j+j+j) (f x-f r-d r*(x-r)-e r*(x-r)^2/2) := by
  have u (y) (hy : y ∈ Set.uIcc r x) : HasDerivAt
      (fun z => f z-d r*z-e r*(z-r)^2/2) (d y-d r-e r*(y-r)) y := by
    convert ((a y hy).sub ((hasDerivAt_id' y).const_mul (d r))).sub
      (((((hasDerivAt_id' y).sub_const r).pow 2).const_mul (e r)).div_const 2) using 1
    ring
  refine (diffBound h u (i:=i+j+j) ?_).eq (by ring)
  intro y hy
  refine lineBound (around h hy) (fun z hz => b z (Set.uIcc_subset_uIcc_left hy hz)) ?_
  intro z hz
  have e' := Set.uIcc_subset_uIcc_left hy hz
  exact diffBound (around h e') (fun w hw => c w (Set.uIcc_subset_uIcc_left e' hw))
    (fun w hw => g w (Set.uIcc_subset_uIcc_left e' hw))

theorem same (s : Scale) (i : ℤ) (x : ℝ) : s.O i (x-x) := by
  apply B.of_abs;rw [sub_self,abs_zero];exact (s.pp _).le
end BorderRank.Tripod.Capped.Rect.HeatFlow
