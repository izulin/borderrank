import BorderRank.TripodMovingArms

/-! # Replacement by a product closer to the boundary of the long arm
The exponent input is stated only for an integral number of bits.
Grouping b positions gives a genuine exact linear formula with the
required number of labels for every sufficiently large block count. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tripod.Moving
open Real Filter
universe u
variable {K : Type u} [Field K] {h : Arms} {x y w : ℝ} {R : ℕ}

theorem bits_budget (hw : 1 ≤ w) (hr : 0 < R) (hR : w ≤ log R) :
    ∃ l : ℕ, (b:ℝ)*(w-gap)/log 2 < l ∧ ∀ n : ℕ, 2^(n*l) ≤ R^(n*b) := by
  let W := (b:ℝ)*(w-gap)/log 2
  let l := ⌊W⌋₊+1
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hg : 0 < w-gap := by unfold gap;linarith
  have hp : 0 ≤ W := by unfold W;positivity
  have h₁ : (l:ℝ) ≤ W + 1 := by
    unfold l
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hp) _
  have h₂ : (l:ℝ)*log 2 ≤ (b:ℝ)*log R := by
    have h₃ : W*log 2 = (b:ℝ)*(w-gap) := div_mul_cancel₀ _ hl.ne'
    have h₄ : (b:ℝ)*gap = 1000000 := by norm_num [b,gap]
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_right h₁ hl.le,log_two.2]
  refine ⟨l,by unfold l;rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one W,?_⟩
  intro n
  have he : (2:ℝ)^(n*l) ≤ (R:ℝ)^(n*b) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast he

theorem auxiliary (s : Contact K h) (ex : Exponent K)
    {t u v : ℝ} (pt : 0 < t) (pu : 0 < u) (pv : 0 < v) (sum : t+u+v = 1)
    (hw : 1 ≤ w) (hr : 0 < R) (hR : w ≤ log R) :
    ∃ B : ℕ, 0 < B ∧ 1000 ∣ B ∧ 4 ≤ (B:ℝ)*gap ∧
    ∃ P : Tensor K, Exact P (R^B) ∧ 0 < s.f P ∧
      (B:ℝ)*(w-gap)*score h.X h.Y h.Z t u v - (B:ℝ)*gap ≤ log (s.f P) ∧
      log (Fintype.card P.shape.X) ≤ (B:ℝ)*(w-gap)*(1-t^2) := by
  obtain ⟨l,hl,hn⟩ := bits_budget hw hr hR
  let W := (b:ℝ)*(w-gap)/log 2
  have pb := b_pos
  have hg : 0 < w-gap := by unfold gap;linarith
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have pw : 0 < W := by unfold W;positivity
  obtain ⟨n,hn₀,hn₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ex t u v W pt pu pv sum pw l hl)).exists
  let P := auxProduct K n W t u v
  obtain ⟨pp,_,hL,hX,_⟩ := aux_round s n pt pu pv sum pw
  have p₀ := selected hn₀
  refine ⟨n*b,Nat.mul_pos hn₀ pb,b_dvd n,p₀,P,pad hn₁ (hn n),pp,?_,?_⟩
  · change (n:ℝ)*W*score h.X h.Y h.Z t u v - 3 ≤ log (s.f P)/log 2 at hL
    rw [le_div_iff₀ hp] at hL
    have h₁ : W*log 2 = (b:ℝ)*(w-gap) := div_mul_cancel₀ _ hp.ne'
    rw [Nat.cast_mul] at p₀ ⊢
    linarith only [hL,p₀,log_two.2,congrArg (fun a : ℝ => (n:ℝ)*a*score h.X h.Y h.Z t u v) h₁]
  · change log (Fintype.card P.shape.X)/log 2 ≤ (n:ℝ)*W*(1-t^2) at hX
    rw [div_le_iff₀ hp] at hX
    have h₁ : W*log 2 = (b:ℝ)*(w-gap) := div_mul_cancel₀ _ hp.ne'
    rw [Nat.cast_mul]
    linarith only [hX,congrArg (fun a : ℝ => (n:ℝ)*a*(1-t^2)) h₁]

namespace Tuned
variable (p : Tuned h x y w)
include p

theorem score_bound (hw : 1 ≤ w) :
    w-998004*gap ≤ (w-gap)*score h.X h.Y h.Z (1000*h.t)
        (h.movedU (1000*h.t)) (h.movedV (1000*h.t)) - gap := by
  have hp := h.tpos
  have hd := gap_pos
  have hg : 0 < w-gap := by unfold gap;linarith
  have h₁ := h.loss (w-gap) (1000*h.t)
  have h₂ : (w-gap)*h.X/(1-h.t)*(1000*h.t-h.t)^2 =
      (h.X/(1-h.t))*((w-gap)*h.t^2)*998001 := by ring
  have h₃ : (w-gap)*h.t^2 ≤ gap := by
    linarith only [p.budget,mul_pos hd (pow_pos hp 2)]
  have h₄ := mul_le_mul p.factor h₃ (by positivity) (by norm_num)
  linarith only [h₁,h₂,h₄,hd]

theorem shorten : (w-gap)*(1-(1000*h.t)^2) ≤ w-1000000*gap := by
  have h₁ : 1000*h.t ≤ 1 := by have := p.tiny;unfold e at this;linarith
  have h₂ := pow_le_pow_left₀ (by have := h.tpos;positivity) h₁ 2
  linarith only [p.budget,mul_le_mul_of_nonneg_left h₂ gap_pos.le]

theorem replacement (s : Contact K h) (ex : Exponent K)
    (hw : 1 ≤ w) (hr : 0 < R) (hR : w ≤ log R) :
    ∃ B : ℕ, 0 < B ∧ 1000 ∣ B ∧ 4 ≤ (B:ℝ)*gap ∧
    ∃ P : Tensor K, Exact P (R^B) ∧ 0 < s.f P ∧
      (B:ℝ)*(w-998004*gap) ≤ log (s.f P) ∧
      log (Fintype.card P.shape.X) ≤ (B:ℝ)*(w-1000000*gap) := by
  have h₁ : 0 < 1-1000*h.t := by have := p.tiny;unfold e at this;linarith
  have h₂ := sub_pos.mpr h.tlt
  have ht := h.tpos
  have hu : 0 < h.movedU (1000*h.t) := by have := h.upos;unfold Arms.movedU;positivity
  have hv : 0 < h.movedV (1000*h.t) := by have := h.vpos;unfold Arms.movedV;positivity
  obtain ⟨B,pb,hb,lg,P,ep,pp,lp,xp⟩ := auxiliary s ex (by positivity)
    hu hv (h.moved_sum _) hw hr hR
  refine ⟨B,pb,hb,lg,P,ep,pp,le_trans ?_ lp,le_trans xp ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (p.score_bound hw) (Nat.cast_nonneg (α:=ℝ) B)]
  · rw [mul_assoc];exact mul_le_mul_of_nonneg_left p.shorten (by positivity)

end Tuned
end BorderRank.Tripod.Moving
