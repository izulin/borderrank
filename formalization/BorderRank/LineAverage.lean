import BorderRank.LineLimits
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
def Cross (k : ℕ) (H : Arms) (x : Position) (μ : Law Position) :=
  ∀ i j : Bool, |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x)
    (atPoint H y)) - (if i=j then span k else 0)| ≤ 4*poly k^12
theorem quadMean (e : Cross k H x μ) (hs : smooth k ≤ s) (c : Close k s m (atPoint H x)) :
    |μ.expect (fun y => quadratic k s m (atPoint H x) (atPoint H y))| ≤ 16*poly k^14/s := by
  have u := quadSize hs c _ (by positivity : 0 ≤ 4*poly k^12) e
  simp only [quadratic,Law.expect_div,Law.expect_sum,Law.expect_mul,Law.expect_sub,
    Law.expect_const]
  exact u.trans_eq (by ring)

theorem remMean (h : Large k) {v : Pt} (est : Estimates k H γ v x μ)
    (e : Cross k H x μ) (hs : smooth k ≤ s) (c : Close k s m (atPoint H x)) :
    |μ.expect (fun y => rem k s m (atPoint H x) (atPoint H y))| ≤
      100*poly k^14*(G s m (atPoint H x)/s) := by
  have q := average_abs (f:=fun y => rem k s m (atPoint H x) (atPoint H y) -
    G s m (atPoint H x)*quadratic k s m (atPoint H x) (atPoint H y)) est.path
      (fun y hy => remClose h hs c hy.1)
  rw [Law.expect_sub,Law.expect_mul] at q
  have a := G_pos (positive hs) m (atPoint H x)
  have l := mul_le_mul_of_nonneg_left (quadMean e hs c) a.le
  rw [← abs_of_pos a,← abs_mul,abs_of_pos a,
    show G s m (atPoint H x)*(16*poly k^14/s)=16*poly k^14*(G s m (atPoint H x)/s) by ring] at l
  have d := div_pos a (positive hs)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp q,abs_le.mp l,d,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=14) (poly_ge k)) d.le]

theorem residual_bound (h : Large k) {v : Pt} (est : Estimates k H γ v x μ)
    (e : Cross k H x μ) : Remainder k μ H x := by
  refine ⟨fun a l => remAny h a l,?_⟩
  intro s m hs
  by_cases c : Close k s m (atPoint H x)
  · exact (remMean h est e hs c).trans (mul_le_mul_of_nonneg_left (budget_low hs) (by positivity))
  have i := average_abs (f:=fun y => rem k s m (atPoint H x) (atPoint H y)) est.path
    (fun y hy => remFar h hs c hy.1)
  exact i.trans (le_mul_of_one_le_left ((abs_nonneg _).trans i)
    (by linarith only [one_le_pow₀ (n:=14) (poly_ge k)]))
end BorderRank.Exceptional.Line
