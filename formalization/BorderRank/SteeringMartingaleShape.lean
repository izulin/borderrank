import BorderRank.SteeringMartingaleSuccess

/-!
# General normalized shapes

The target masses z need not be equal. The positive number c is a third
of a common lower bound on them, leaving room for the bias and its initial
compensation. The prices may vanish on the boundary of the strict region.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Finset Real Phase

structure Direction where
  z : Triple
  c : ℝ
  pos : 0 < c
  lower : ∀ i, 3*c ≤ z i
  upper : ∀ i, z i ≤ 1/2
  total : ∑ i, z i = 1

namespace Direction

variable (g : Direction)

theorem c_le : g.c ≤ 1 := by linarith [g.lower 0,g.upper 0]
theorem positive (i : Fin 3) : 0 < g.z i := by linarith [g.lower i,g.pos]
theorem normalized : Steering.total g.z = 1 := by simpa only [Steering.total,Fin.sum_univ_three] using g.total
theorem price_nonneg (i : Fin 3) : 0 ≤ prices g.z i := by
  have hl := g.positive (i+1)
  have hr := g.positive (i+2)
  unfold prices side
  exact div_nonneg (by linarith [g.upper i]) (by positivity)

theorem small : ‖g.z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_eq_abs,abs_of_pos (g.positive i)]
  linarith [g.upper i]

theorem side_le (i : Fin 3) : |side g.z i| ≤ 1 := by
  have hl := g.positive (i+1)
  have hr := g.positive (i+2)
  unfold side
  rw [abs_of_pos (by positivity)]
  linarith only [mul_le_mul (g.upper (i+1)) (g.upper (i+2)) hr.le (by norm_num)]

def κ := Move.rate (g.c/8)/2

theorem κ_pos : 0 < g.κ := div_pos (Move.rate_pos (div_pos g.pos (by norm_num))) (by norm_num)

theorem recover (v : Triple) :
    gain g.z (proj g.z v) = v - dot (prices g.z) v • side g.z := by
  have h₀ := g.positive 0
  have h₁ := g.positive 1
  have h₂ := g.positive 2
  funext i
  fin_cases i <;> norm_num [gain,proj,side,Fin.reduceAdd] <;> field_simp <;> ring

/-- Recover a raw side from the corrected shape and price for arbitrary
strict or boundary directions. -/
theorem projection (x : Position) :
    x.gain - (Move.start g.z x).price • side g.z =
      gain g.z ((Move.start g.z x).y + g.z - Move.unit x.out) := by
  have h : (Move.start g.z x).y + g.z - Move.unit x.out = proj g.z x.gain := by
    change proj g.z x.gain + Move.unit x.out - g.z + g.z - Move.unit x.out = _
    rw [sub_add_cancel,add_sub_cancel_right]
  rw [h,g.recover]
  rfl

theorem window {s w B L : ℝ} {x : Position} (hs : 1 ≤ s) (hw : 1 ≤ w)
    (h : test (prices g.z) L B s w (Move.start g.z x)) (i : Fin 3) :
    |x.gain i - side g.z i * paid L s| ≤ B + (12 + 3*‖prices g.z‖)*s := by
  let y := Move.start g.z x
  have ht := zero_lt_one.trans_le hs
  have hy : ‖y.y‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro k
    have h₁ := shape_bound (zero_lt_one.trans_le hw) h.1 k
    rw [abs_div,abs_of_pos ht] at h₁
    exact (div_le_one ht).mp (h₁.trans ((div_le_one (sqrt_pos.mpr
      (zero_lt_one.trans_le hw))).mpr (one_le_sqrt.mpr hw)))
  have hside : |x.gain i - y.price*side g.z i| ≤ 4*(s+2) := by
    have h₁ := (coord_le _ i).trans (gain_le g.z (y.y + g.z - Move.unit x.out))
    rw [← g.projection x] at h₁
    apply h₁.trans
    have h₂ : ‖y.y + g.z - Move.unit x.out‖ ≤ s+2 := by
      apply le_trans (norm_sub_le _ _)
      linarith only [norm_add_le y.y g.z,hy,g.small,Move.unit_le x.out]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left g.small (by norm_num : (0:ℝ) ≤ 4))
      h₂ (norm_nonneg _) (by norm_num)
  have hq : |potential (prices g.z) y.y s| ≤ 3*‖prices g.z‖*s := by
    rw [potential,abs_div,abs_of_pos (by positivity : 0 < 4*s),div_le_iff₀ (by positivity),
      quad_neg_price,abs_neg,← gain_self]
    apply le_trans (dot_le _ _)
    apply le_trans (mul_le_mul_of_nonneg_left (gain_le _ _) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (norm_nonneg (prices g.z))]
  have hprice : |y.price-paid L s| ≤ B+3*‖prices g.z‖*s := by
    have h₁ : |y.price-paid L s-potential (prices g.z) y.y s| ≤ B := h.2
    rw [← sub_add_cancel (y.price-paid L s) (potential _ y.y s)]
    exact (abs_add_le _ _).trans (add_le_add h₁ hq)
  rw [show x.gain i-side g.z i * paid L s = x.gain i-y.price*side g.z i +
    (y.price-paid L s)*side g.z i by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith only [hside,hprice,hs,mul_le_of_le_one_right
    (abs_nonneg (y.price-paid L s)) (g.side_le i)]

end Direction
end BorderRank.Steering.GoodPath.Shape
