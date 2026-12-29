import BorderRank.SteeringMartingaleShapeRoute

/-! # Uniform constants for normalized shapes with a common positive mass floor -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Real Finset Phase

def pBound (c : ℝ) := 1/c^2
def nBound (c : ℝ) := 6*pBound c
def devBound (c : ℝ) :=
  nBound c ^ 4 *
    (8*(8*((4*(64+2))^4 + 4^4*(3*(3*64+4*64^2))) + 2048^4*exp (2*(2*204+2))))
def resBound (c : ℝ) :=
  3*pBound c*(1024+4*(3+devBound c)) + (1+3072*pBound c)*204
def totalBound (c : ℝ) := Move.constant (pBound c) 64 (devBound c) (resBound c)
def lossBound (c : ℝ) :=
  let A := 4+nBound c*(2+204)
  12*A*nBound c + 2*(3*pBound c + 6*pBound c*A*nBound c)

namespace Direction
variable (g : Direction)

theorem side_ge (i : Fin 3) : g.c^2 ≤ side g.z i := by
  have h₁ : g.c ≤ g.z (i+1) := by linarith only [g.lower (i+1),g.pos]
  have h₂ : g.c ≤ g.z (i+2) := by linarith only [g.lower (i+2),g.pos]
  unfold side
  linarith only [mul_le_mul h₁ h₂ g.pos.le (g.positive _).le,
    mul_pos (g.positive (i+1)) (g.positive (i+2))]

theorem price_le : ‖prices g.z‖ ≤ pBound g.c := by
  have hc := g.pos
  apply (pi_norm_le_iff_of_nonneg (by unfold pBound;positivity)).mpr
  intro i
  have he := g.side_ge i
  rw [norm_eq_abs,abs_of_nonneg (g.price_nonneg i)]
  exact (div_le_div_of_nonneg_right (by linarith [g.positive i] : 1 - 2*g.z i ≤ 1)
    ((sq_nonneg _).trans he)).trans (one_div_le_one_div_of_le (by positivity) he)

theorem proj_le : normProj g.z ≤ nBound g.c := by
  have hc := g.pos
  have h : ‖fun i => (side g.z i)⁻¹‖ ≤ pBound g.c := by
    apply (pi_norm_le_iff_of_nonneg (by unfold pBound;positivity)).mpr
    intro i
    have he := g.side_ge i
    have hs : 0 ≤ side g.z i := (sq_nonneg _).trans he
    rw [norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs),← one_div]
    exact one_div_le_one_div_of_le (by positivity) he
  apply le_trans (mul_le_mul_of_nonneg_right g.small
    (by positivity : 0 ≤ 3*‖fun i => (side g.z i)⁻¹‖ + 3*‖prices g.z‖))
  unfold nBound
  linarith only [h,g.price_le]

theorem dev_le : Move.deviationBound g.z 64 204 ≤ devBound g.c := by
  unfold Move.deviationBound devBound
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normProj_nonneg _) g.proj_le 4)
  positivity

theorem res_le : Move.residualBound g.z 64 204 ≤ resBound g.c := by
  have hd := Move.deviationBound_nonneg g.z (by norm_num : (0:ℝ) ≤ 64) 204
  have hb := (norm_nonneg _).trans g.price_le
  unfold Move.residualBound Move.residualScale resBound
  gcongr <;> first | exact g.price_le | exact g.dev_le

set_option maxHeartbeats 600000 in
theorem constant_mono {P D A P' D' A' : ℝ} (hp : 0 ≤ P) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hp' : P ≤ P') (hd' : D ≤ D') (ha' : A ≤ A') :
    Move.constant P 64 D A ≤ Move.constant P' 64 D' A' := by
  have := hp.trans hp'
  have := hd.trans hd'
  have := ha.trans ha'
  unfold Move.constant
  gcongr

theorem phase_le : Move.phaseConstant g.z 64 204 ≤ totalBound g.c :=
  constant_mono (norm_nonneg _) (Move.deviationBound_nonneg g.z (by norm_num) 204)
    (Move.residualBound_nonneg g.z (by norm_num) (by norm_num)) g.price_le g.dev_le g.res_le

theorem phase_nonneg : 0 ≤ Move.phaseConstant g.z 64 204 :=
  Move.constant_nonneg (norm_nonneg _) (Move.deviationBound_nonneg g.z (by norm_num) 204)
    (Move.residualBound_nonneg g.z (by norm_num) (by norm_num)) (by norm_num)

theorem loss_le : allowance g.z 204 ≤ lossBound g.c := by
  have h₁ := normProj_nonneg g.z
  have h₂ := h₁.trans g.proj_le
  have h₃ := (norm_nonneg _).trans g.price_le
  unfold allowance roundingConstant gainCap lossBound
  dsimp
  gcongr <;> first | exact g.price_le | exact g.proj_le

def k' (c : ℝ) := max 200 ⌈max (max (112/c) (2/Move.rate (c/8)))
  (max (2*(1/c)^5) (max (2*(8*(19*totalBound c+2*64^2)*(160*64))^5)
    (8*lossBound c*204)))⌉₊
def d' (c : ℝ) := max 10 ⌈max (112/c) (24/(Move.rate (c/8)/2))⌉₊
def B' (c : ℝ) := max 1 (max (48*pBound c) (16*(3072*pBound c*204)))
def δ' (c : ℝ) := min 1 (1/(1+48*totalBound c*64))
def kmin := k' g.c
def dmin := d' g.c
def Bmin := B' g.c
def δmax := δ' g.c

theorem δmax_pos : 0 < g.δmax := by
  have h := g.phase_nonneg.trans g.phase_le
  unfold δmax δ'
  positivity

theorem δmax_le : g.δmax ≤ 1 := min_le_left _ _
theorem Bmin_ge : 1 ≤ g.Bmin := le_max_left _ _
theorem kmin_ge : 200 ≤ g.kmin := le_max_left _ _
theorem dmin_ge : 10 ≤ g.dmin := le_max_left _ _

theorem large_bounds {k d : ℕ} (hk : g.kmin ≤ k) (hd : g.dmin ≤ d) :
    Large g d k ∧ 24 ≤ g.κ*d ∧
    2*(8*(19*Move.phaseConstant g.z 64 204+2*64^2)*(160*64))^5 ≤ R k ∧
    8*allowance g.z 204*204 ≤ R k := by
  have hk₀ := g.kmin_ge.trans hk
  have hd₀ := g.dmin_ge.trans hd
  have hR : (k:ℝ) ≤ R k := by
    exact_mod_cast (show k ≤ R k by have := large hk₀;omega)
  have hp : 1 ≤ (R k:ℝ) := le_trans (by exact_mod_cast (show 1 ≤ k by omega)) hR
  unfold kmin k' at hk
  unfold dmin d' at hd
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (Nat.ceil_le.mp (max_le_iff.mp hd).2)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp ((Nat.ceil_le.mp (max_le_iff.mp hk).2).trans hR)
  obtain ⟨h₃,h₅⟩ := max_le_iff.mp h₃
  obtain ⟨h₄,h₆⟩ := max_le_iff.mp h₄
  obtain ⟨h₆,h₇⟩ := max_le_iff.mp h₆
  refine ⟨⟨hk₀,hd₀,(div_le_iff₀ g.pos).mp h₁,(div_le_iff₀ g.pos).mp h₃,?_,h₄⟩,
    ?_,le_trans ?_ h₆,le_trans ?_ h₇⟩
  · have he := Move.rate_pos (div_pos g.pos (by norm_num : (0:ℝ) < 8))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp (h₅.trans (le_self_pow₀ hp (by decide : 7 ≠ 0)))
  · rw [mul_comm]
    exact (div_le_iff₀ g.κ_pos).mp h₂
  · have hc := g.phase_nonneg
    gcongr
    exact g.phase_le
  · gcongr
    exact g.loss_le

theorem weight_ok {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ g.δmax) :
    48*Move.phaseConstant g.z 64 204*δ*64 ≤ 1 := by
  have h' := g.phase_nonneg.trans g.phase_le
  have hh := (le_div_iff₀ (by positivity)).mp (h.trans (min_le_right _ _ :
    g.δmax ≤ 1/(1+48*totalBound g.c*64)))
  linarith only [hδ,hh,mul_le_mul_of_nonneg_right g.phase_le hδ]

end Direction
end BorderRank.Steering.GoodPath.Shape
