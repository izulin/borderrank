import BorderRank.TripodRectVolume

/-! The capped reciprocal estimate for a fixed strict rectangular ray. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w U : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def setup (L C : ℝ) := 1024*(reserve L C)^2*(exp 5)^2

def bound (L B₀ C : ℝ) :=
  max (charge (budget L B₀) (reserve L C))
    (16*setup L C*(⌈L⌉₊:ℝ)^2*sep (width L B₀ C)^2)

theorem bound_nonneg (L B₀ C : ℝ) : 0 ≤ bound L B₀ C :=
  le_trans (by unfold setup; positivity) (le_max_right _ _)

theorem mass_of_volume (kpt : Saved L B₀ C d J M H S)
    (hk : (each M k:ℝ) ≤ 2*required (reserve L C) Λ (normalizer M d H S) ⌈L⌉₊)
    (hv : √(M:ℝ)*exp (Λ-5) ≤ 4*(↑(3*each M k+1:ℕ):ℝ)*(sep (width L B₀ C)*d)) :
    mass (Ico J (J+M)) H ≤ bound L B₀ C * ray 1 d M := by
  have hc : 0 ≤ logarithm (d^2) M := by
    linarith [log_floor kpt.base kpt.scale kpt.large]
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := kpt.many;omega)
  have hp : 0 ≤ mass (Ico J (J+M)) H := by unfold mass;positivity
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2) hp
  rw [mul_pow,sq_sqrt hm.le] at h₁
  have h₂ := initial_bound kpt (show 1024*(reserve L C)^2*(exp 5)^2 ≤ setup L C from le_rfl) hk
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)*exp (Λ-5)^2 by positivity)
  apply h₁.trans
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 16*(sep (width L B₀ C)*d)^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right
    (le_max_right (charge (budget L B₀) (reserve L C))
      (16*setup L C*(⌈L⌉₊:ℝ)^2*sep (width L B₀ C)^2))
    (show 0 ≤ d^2 * logarithm (d^2) M * (M:ℝ)*exp (Λ-5)^2 by positivity)
  rw [ray,div_one,one_mul,← logarithm]
  unfold bound
  linarith only [h₃,h₄]

theorem Frame.capped (f : Frame g h L w B₀ C d)
    (s : Contact K h) (li : ∀ j, s.Li j) (fill : Fill.{u} L U) (game : Policy B₀ C w U g) (J M : ℕ) :
    (∑ j ∈ Ico J (J+M), 1/fee K g w j ^ 2) ≤ Rect.bound L B₀ C * ray 1 d M := by
  by_cases he : M = 0
  · subst M
    simp [ray]
  by_contra! big
  obtain ⟨S,kpt⟩ := keep (f.base.trans f.budget_ge) (f.bound.trans f.reserve_ge) f.scale
    (show 1 ≤ M by omega) (fun i _ => fee_ge s f.leg w i)
    (le_max_left _ _) big
  obtain ⟨v⟩ := Stop.histogram (f.slots kpt)
  obtain ⟨k,need,cost⟩ := f.get_level kpt (Λ := (8+w)*M+w*J) rfl
  exact not_le.mpr big (mass_of_volume kpt cost (f.volume s li kpt v fill game rfl need))

theorem capped (G : Geometry K) (h : Arms) (g : Direction)
    (e : g.z = Walk.z h) (cheap : h.t ≤ 3*h.A) (hl : 1 ≤ L) (hw : 1 ≤ L*w) (hg : 1 ≤ L*g.c)
    (hb : 4 ≤ B₀) (hc : 1 ≤ C) (fill : Fill.{u} L U) (game : Policy B₀ C w U g) (J M : ℕ) :
    (∑ j ∈ Ico J (J+M), 1/fee K g w j ^ 2) ≤ bound L B₀ C * ray 1 (1/h.A) M := by
  have hd : 1 ≤ 1/h.A := (one_le_div h.Apos).mpr (by linarith [h.A_le])
  have f : Frame g h L w B₀ C (1/h.A) :=
    ⟨hl,hw,hg,hb,hc,e,hd,by rw [mul_one_div,div_self h.Apos.ne'],cheap⟩
  exact f.capped (G.point h) (G.li h) fill game J M

end BorderRank.Tripod.Capped.Rect
