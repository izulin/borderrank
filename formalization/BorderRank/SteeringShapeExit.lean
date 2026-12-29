import BorderRank.SteeringMany
import BorderRank.SteeringShapeDeliver

/-! The extra endpoint test controls the unpriced shift by a square root
and the loss in each actual wire by an absolute amount. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real GoodPath GoodPath.Shape Phase

def deviation (c : ℝ) := 2+1/√(Direction.δ' c)
def shift (c : ℝ) := Direction.B' c + 3*pBound c / Direction.δ' c

theorem deviation_nonneg (c : ℝ) : 0 ≤ deviation c := by
  unfold deviation;positivity

variable {g : Direction} {x : Position} {L r : ℝ}

theorem endpoint (g : Direction) (hr : 1 ≤ r)
    (h : Phase.test (prices g.z) L g.Bmin (r^5) (weight (r^5) g.δmax r)
      (Move.start g.z x)) :
    ∃ v : Triple, total v=0 ∧ (∀ i, |v i| ≤ deviation g.c * √(r^5)) ∧
    ∀ i, side g.z i * paid L (r^5) - gain g.z v i - shift g.c ≤ x.gain i := by
  let y := Move.start g.z x
  have hδ := g.δmax_pos
  have hs : 1 ≤ r^5 := one_le_pow₀ hr
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hy : ‖y.y‖ ≤ √(r^5)/√g.δmax := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [norm_eq_abs]
    exact shape_exit hδ hp h.1 i
  have hw : ‖y.y‖^2 ≤ r^5 / g.δmax := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt hδ.le]
  have hq : |potential (prices g.z) y.y (r^5)| ≤ 3*pBound g.c / g.δmax := by
    rw [potential,abs_div,abs_of_pos (by positivity : 0 < 4*r^5),div_le_iff₀ (by positivity),
      quad_neg_price,abs_neg,← gain_self]
    apply (dot_le _ _).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left g.price_le (by norm_num : (0:ℝ) ≤ 3))
      (gain_le _ _) (norm_nonneg _) (by unfold pBound;positivity)).trans
    have hn := (norm_nonneg _).trans g.price_le
    rw [le_div_iff₀ hδ] at hw
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hw hn]
  have he : |y.price-paid L (r^5)| ≤ shift g.c := by
    have e : |y.price-paid L (r^5)-potential (prices g.z) y.y (r^5)| ≤ g.Bmin := h.2
    rw [← sub_add_cancel (y.price-paid L (r^5)) (potential _ _ _)]
    exact (abs_add_le _ _).trans (add_le_add e hq)
  let v := -(y.y + g.z - Move.unit x.out)
  have neg : v = (-1:ℝ) • (y.y + g.z - Move.unit x.out) := by simp [v]
  refine ⟨v,?_,?_,?_⟩
  · rw [neg,total_smul,total_sub,total_add,g.normalized,total_unit]
    have hzero : total y.y = 0 := total_coordinate g.positive g.normalized x
    rw [hzero];ring
  · intro i
    apply (coord_le _ i).trans
    rw [show v = -(y.y+g.z-Move.unit x.out) by rfl,norm_neg]
    apply (norm_sub_le _ _).trans
    change _ ≤ (2+1/√g.δmax)*√(r^5)
    linarith only [norm_add_le y.y g.z,hy,g.small,Move.unit_le x.out,one_le_sqrt.mpr hs,
      show (1/√g.δmax)*√(r^5) = √(r^5)/√g.δmax by ring]
  intro i
  have eq : gain g.z v i = -(x.gain i-y.price*side g.z i) := by
    rw [neg,gain_smul,← g.projection x]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,neg_one_mul]
    rfl
  have e := (abs_le.mp ((show |(y.price-paid L (r^5))*side g.z i| ≤ shift g.c by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g.side_le i)).trans he))).1
  rw [eq]
  linarith

theorem end_bound {n k₀ : ℕ} (p : Clock.Route n k₀) (hk : 200 ≤ k₀)
    (h : check g.z p.r g.Bmin (Clock.R k₀*log 2) g.δmax p.N x) :
    ∃ v : Triple, total v=0 ∧ (∀ i, |v i| ≤ deviation g.c * √(Clock.R k₀ * log 2)) ∧
    ∀ i, side g.z i * paid (n * log 2) (Clock.R k₀*log 2) -
      gain g.z v i - shift g.c ≤ x.gain i := by
  have he : p.r 0 ^ 5 = n*log 2 := by unfold Clock.Route.r;rw [Clock.root_pow,p.start]
  have ht : p.r p.N ^ 5 = Clock.R k₀ * log 2 := by unfold Clock.Route.r;rw [Clock.root_pow,p.stop]
  have hr : 1 ≤ p.r p.N :=
    (by norm_num : (1:ℝ) ≤ 4).trans (phase_root_lower p hk (j:=p.N) le_rfl).1
  unfold check at h
  rw [he,← ht] at h
  rw [← ht]
  exact endpoint g hr h

end BorderRank.Steering.Frame.Shape
