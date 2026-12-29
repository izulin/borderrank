import BorderRank.TripodRectDensity
import BorderRank.ScalarExtension

/-! The fixed-shape consequence of Theorem 4.1. The contact is chosen
at the unrounded shape. Thus it remains fixed as N varies, and the
cutoff for absorbing the coefficient is independent of the field. -/
noncomputable section
namespace BorderRank
open Real Tripod Filter Exceptional
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u

namespace Fixed
variable {a b c : ℝ}

def Lower (a b c : ℝ) : Prop :=
  ∃ n : ℕ, ∀ {K : Type u} [Field K] [Infinite K], Geometry K → ∀ N : ℕ, n ≤ N →
    (N:ℝ)^curve a b c * (log N)^((1:ℝ)/11550) ≤
      br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊)

theorem Lower.turn (p : Lower.{u} b c a) : Lower.{u} a b c := by
  obtain ⟨n,e⟩ := p
  refine ⟨n,?_⟩
  intro K _ _ G N hn
  have eq := rotate_eq K 1 ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊
  rw [br_one,br_one] at eq
  rw [← eq,← Capped.Rect.curve_turn a b c]
  exact e G N hn

theorem sorted_lower (p : Interior a b c) (l : c ≤ a) (r : c ≤ b) : Lower.{u} a b c := by
  obtain ⟨pa,pb,pc,_,_,st⟩ := p
  obtain ⟨h,hu,hv,hf,_⟩ := strict_shape pc l r st
  rw [show curve c a b = curve a b c by unfold curve;ring] at hf
  have pw : 0 < curve a b c := by unfold curve;positivity
  obtain ⟨lam,hlam,hs⟩ := strict_conversion.{max 1 u} exp_pos_tripod escapeFactor_pos labelFactor_pos
  have ph := h.Apos
  obtain ⟨n,e⟩ := absorb (show 0 < lam * curve a b c * h.A^2 by positivity)
  refine ⟨max n ⌈exp 1⌉₊,?_⟩
  intro K _ _ G N hn
  have h₁ : exp 1 ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have np := (exp_pos _).trans_le h₁
  have ln := (le_log_iff_exp_le np).mpr h₁
  let S (x : ℝ) := ⌈(N:ℝ)^x⌉₊
  have sp (x : ℝ) : 0 < S x := Nat.ceil_pos.mpr (by positivity)
  have cmp (x : ℝ) : log N*x ≤ log (S x) := by
    rw [mul_comm,← log_rpow np]
    exact log_le_log (by positivity) (Nat.le_ceil _)
  let s := G.point h
  let T := mm K (S a) (S b) (S c)
  have hp : 1 ≤ s.f T := price_ge_one s (sp a) (sp b) (sp c)
  have ht := zero_lt_one.trans_le hp
  have price : log N *curve a b c ≤ log (s.f T) := by
    rw [contact_formula s (sp a) (sp b) (sp c)]
    linarith only [congrArg (fun u => log N * u) hf,
      mul_le_mul_of_nonneg_left (add_le_add (cmp a) (cmp b)) h.Xpos.le,
      mul_le_mul_of_nonneg_left (add_le_add (cmp c) (cmp b)) h.Ypos.le,
      mul_le_mul_of_nonneg_left (add_le_add (cmp c) (cmp a)) h.Zpos.le]
  have ideal : (N:ℝ)^curve a b c ≤ s.f T :=
    (log_le_log_iff (by positivity) ht).mp (by rw [log_rpow np,mul_comm];exact price)
  have hi := s.strict hu hv (shiftRuns s G.rank (G.site h).placement hu hv)
    (labels s (G.li h)) hs (r:=1) (by decide) hp (s.mm_gap (sp a) (sp b) (sp c))
  rw [br_one,Nat.cast_one,div_one,log_one,add_zero,one_mul,one_div,div_inv_eq_mul] at hi
  have logbr := price.trans (log_le_log ht (s.le_br T))
  apply le_trans _ ((le_div_iff₀ ht).mp hi)
  rw [mul_comm]
  apply mul_le_mul _ ideal (by positivity) (by positivity)
  apply (rpow_le_rpow_of_exponent_le ln separationExponent_gt.le).trans
  apply (e N ((le_max_left _ _).trans hn)).trans
  have pl := zero_le_one.trans ln
  apply rpow_le_rpow (by positivity) _ exp_pos_tripod.le
  linarith only [mul_le_mul_of_nonneg_left logbr (show 0 ≤ lam*h.A^2 by positivity)]

theorem lower (p : Interior a b c) : Lower.{u} a b c := by
  rcases le_total c a with h₁|h₁
  · rcases le_total c b with h₂|h₂
    · exact sorted_lower p h₁ h₂
    · exact (sorted_lower p.rotate.rotate h₂ (h₂.trans h₁)).turn.turn
  rcases le_total a b with h₂|h₂
  · exact (sorted_lower p.rotate h₂ h₁).turn
  · exact (sorted_lower p.rotate.rotate (h₂.trans h₁) h₂).turn.turn

end Fixed
end BorderRank
