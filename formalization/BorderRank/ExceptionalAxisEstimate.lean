import BorderRank.ExceptionalAxisCross

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Axis
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {v : Pt}
  {x : Position} {μ : Steering.Law Position}


def threshold (c : ℝ) := max (100*Rect.phaseK c) (max (3*Rect.phaseK c/c) (9*Rect.phaseK c/c^2))

theorem row_norm (i : Bool) : ‖row i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [norm_eq_abs]
  exact row_small _ _

theorem row_dot (i : Bool) (u : Triple) : |dot (row i) u| ≤ 3*‖u‖ := by
  apply (dot_le _ _).trans
  linarith only [mul_le_mul_of_nonneg_right (row_norm i) (norm_nonneg u)]

variable (w : Window k a R c U H (1,γ) t) (large : threshold c ≤ poly k)
include w large

omit w in
theorem charge : 100*Rect.phaseK c ≤ poly k := (le_max_left _ _).trans large

omit w in
theorem charge' : Rect.phaseK c ≤ poly k := by
  have hk : 0 ≤ Rect.phaseK c := by unfold Rect.phaseK; positivity
  linarith only [charge large,hk]

theorem expand (i : Bool) {u A : ℝ} (hn : 0 ≤ A) (hu : |u| ≤ 3*(Rect.phaseK c*A)) :
    |u / denom H i| ≤ poly k*A := by
  have hc : 3*Rect.phaseK c/c ≤ poly k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans large
  have cp := w.patch.pos
  rw [abs_div,abs_of_pos (de_pos H i),div_le_iff₀ (de_pos H i)]
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (de_low w i) (mul_nonneg (poly_pos k).le hn))
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp hc) hn]

theorem path (est : Rect.Estimates (z H) (Rect.phaseK c) (span k) (eps k)
    (move H v) x μ) :
    μ.All (fun y => ‖atPoint H y-atPoint H x‖ ≤ poly k*span k ∧
      |cash (z H) (span k) x y| ≤ poly k*span k) := by
  apply all_imp est.path
  intro y hy
  have bound (i : Bool) : |dx i (atPoint H x) (atPoint H y)| ≤ poly k*span k := by
    rw [row_eq]
    apply expand w large i (span_pos _).le
    exact (row_dot _ _).trans (mul_le_mul_of_nonneg_left hy.1 (by norm_num))
  refine ⟨?_,hy.2.trans (mul_le_mul_of_nonneg_right (charge' large) (span_pos _).le)⟩
  change max ‖(atPoint H y).1-(atPoint H x).1‖ ‖(atPoint H y).2-(atPoint H x).2‖ ≤ _
  rw [norm_eq_abs,norm_eq_abs]
  exact max_le (bound true) (bound false)

theorem mean (est : Rect.Estimates (z H) (Rect.phaseK c) (span k) (eps k)
    (move H v) x μ) (i : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)) - span k*X i v| ≤
      poly k*(‖v‖+span k*‖v‖^2+eps k) := by
  let S := Rect.stepShape (z H) x
  let Q := avg μ S - (2*span k) • move H v
  let E := ‖v‖+span k*‖v‖^2+eps k
  have hk : 0 ≤ Rect.phaseK c := by unfold Rect.phaseK; positivity
  have hs := span_pos k
  have he := eps_pos k
  have hp : 0 ≤ E := by unfold E;positivity
  have hq : ‖Q‖ ≤ Rect.phaseK c*E := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk hp)).mpr
    intro l
    rw [norm_eq_abs]
    apply (est.mean l).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (move_le _ _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (move_le _ _) 2)
      hs.le)) le_rfl) hk
  have hh := expand w large i hp ((row_dot i Q).trans (mul_le_mul_of_nonneg_left hq (by norm_num)))
  unfold Q S at hh
  rw [dot_sub,dot_smul,row_mean,sub_div,mul_div_cancel_right₀ _ (de_pos H i).ne'] at hh
  simpa only [row_eq,Steering.Law.expect_div,avg_dot] using hh

theorem cross (est : Rect.Estimates (z H) (Rect.phaseK c) (span k) (eps k)
    (move H v) x μ) (i j : Bool) :
    |μ.expect (fun y => dx i (atPoint H x) (atPoint H y)*dx j (atPoint H x) (atPoint H y))-
      (if i=j then span k else 0)| ≤
      poly k*(√(span k)+span k^2*‖v‖+span k^2*eps k) := by
  have hc : 9*Rect.phaseK c/c^2 ≤ poly k := (le_trans (le_max_right _ _) (le_max_right _ _)).trans large
  have he := eps_pos k
  exact (cross_value w est i j).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem price (est : Rect.Estimates (z H) (Rect.phaseK c) (span k) (eps k)
    (move H v) x μ) :
    |μ.expect (cash (z H) (span k) x) + span k/2*energy (direction γ) v| ≤
      poly k*(‖v‖^2+eps k) := by
  have he := eps_pos k
  have eq : span k/2*energy (direction γ) v =
      4*span k*dot (Rect.arm (z H)*move H v) (move H v) := by
    linarith only [congrArg (fun x => span k*x) (bill w v)]
  rw [eq]
  apply est.price.trans
  exact mul_le_mul (charge' large) (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (move_le _ _) 2) le_rfl) (by positivity) (poly_pos _).le

end Axis
end BorderRank.Exceptional.Line
