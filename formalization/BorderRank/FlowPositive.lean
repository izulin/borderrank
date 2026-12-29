import BorderRank.HeatKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Set
variable {x y z w a b : ℝ} {f f' : ℝ → ℝ}

theorem left_deriv (h : HasDerivAt f a x) (he : y < x)
    (l : ∀ t ∈ Icc y x, f x ≤ f t) : a ≤ 0 := by
  refine le_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) ?_
  filter_upwards [Ioo_mem_nhdsLT he] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (l _ ⟨ht.1.le,ht.2.le⟩))
    (sub_nonpos.mpr ht.2.le)

theorem right_deriv (h : HasDerivAt f a x) (he : x < y)
    (l : ∀ t ∈ Icc x y, f x ≤ f t) : 0 ≤ a := by
  refine ge_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) ?_
  filter_upwards [Ioo_mem_nhdsGT he] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (l _ ⟨ht.1.le,ht.2.le⟩)) (sub_nonneg.mpr ht.1.le)

theorem second (h : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t)
    (h' : HasDerivAt f' a x) (zero : f' x = 0) (he : x < y)
    (l : ∀ t ∈ Icc x y, f x ≤ f t) : 0 ≤ a := by
  by_contra! neg
  have m : ∀ᶠ t : ℝ in 𝓝[>] x, slope f' x t < 0 :=
    (h'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds neg)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp m
  let t := min b y
  have ht : x < t := lt_min hb he
  have ty : t ≤ y := min_le_right _ _
  have h₀ := fun v (hv : v ∈ Icc x t) => h v ⟨hv.1,hv.2.trans ty⟩
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f f' ht
    (continuousOn_of_forall_continuousAt fun v hv => (h₀ v hv).continuousAt)
    (fun v hv => h₀ v (Ioo_subset_Icc_self hv))
  have u := hb' (show c ∈ Ioo x b from ⟨hc.1,hc.2.trans_le (min_le_left _ _)⟩)
  change slope f' x c < 0 at u
  rw [slope_def_field,zero,sub_zero,e] at u
  exact (not_lt_of_ge (div_nonneg (div_nonneg
    (sub_nonneg.mpr (l t ⟨ht.le,ty⟩)) (sub_nonneg.mpr ht.le)) (sub_nonneg.mpr hc.1.le))) u

theorem maximum {P Q R : ℝ → ℝ → ℝ} {m T M : ℝ}
    (hm : 0 ≤ m) (ht : 0 ≤ T)
    (cont : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r → ContinuousAt (fun p : ℝ × ℝ => P p.1 p.2) (t,r))
    (space : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r → HasDerivAt (P t) (Q t r) r)
    (two : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r → HasDerivAt (Q t) (R t r) r)
    (time : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r →
      HasDerivAt (fun s => P s r) (m * Q t r + r * R t r) t)
    (bound : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r → -M ≤ P t r)
    (init : ∀ r : ℝ, 0 ≤ r → 0 ≤ P 0 r) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ P T x := by
  by_contra! neg
  let ε := -P T x/(2*((m+1)*T+x+1))
  have e : 0 < ε := by unfold ε;exact div_pos (by linarith) (by positivity)
  have d : ε*(2*((m+1)*T+x+1)) = -P T x := div_mul_cancel₀ _ (by positivity)
  let Y := max (M/ε) (x+1)
  have yx : x < Y := lt_of_lt_of_le (by linarith : x < x+1) (le_max_right _ _)
  have y : M ≤ Y*ε := (div_le_iff₀ e).mp (le_max_left _ _)
  let F (p : ℝ × ℝ) := P p.1 p.2+ε*((m+1)*p.1+p.2)
  obtain ⟨⟨t,r⟩,⟨h₀,h₁⟩,h⟩ := (isCompact_Icc.prod (isCompact_Icc :
    IsCompact (Icc 0 Y))).exists_isMinOn (f:=F)
    (show Set.Nonempty (Icc 0 T ×ˢ Icc 0 Y) from ⟨(T,x),⟨ht,le_rfl⟩,hx,yx.le⟩)
    (continuousOn_of_forall_continuousAt (by
      rintro ⟨t,r⟩ ⟨a,b⟩
      exact (cont t r a.1 b.1).add (by fun_prop)))
  change t ∈ Icc 0 T at h₀
  change r ∈ Icc 0 Y at h₁
  have n := h (show (T,x) ∈ Icc 0 T ×ˢ Icc 0 Y from ⟨⟨ht,le_rfl⟩,hx,yx.le⟩)
  have sn : P t r+ε*((m+1)*t+r) < 0 := by dsimp [F] at n;linarith
  have pt : 0 < t := h₀.1.lt_of_ne (by
    rintro rfl
    linarith [init r h₁.1,mul_nonneg e.le h₁.1])
  have pr : r < Y := h₁.2.lt_of_ne (by
    intro eq
    rw [← eq] at y
    linarith [bound t r pt.le h₁.1,mul_pos e (mul_pos (by linarith : 0 < m+1) pt)])
  have t₁ : HasDerivAt (fun t => F (t,r)) (m*Q t r+r*R t r+ε*(m+1)) t := by
    convert (time t r pt.le h₁.1).add ((((hasDerivAt_id' t).const_mul (m+1)).add_const r).const_mul ε) using 1
    ring
  have t₂ : m*Q t r+r*R t r+ε*(m+1) ≤ 0 :=
    left_deriv t₁ pt (fun u hu => h (show (u,r) ∈ Icc 0 T ×ˢ Icc 0 Y from
      ⟨⟨hu.1,hu.2.trans h₀.2⟩,h₁⟩))
  let G u := F (t,u)
  let D u := Q t u+ε
  have sp (u : ℝ) (hu : 0 ≤ u) : HasDerivAt G (D u) u := by
    simpa only [mul_one] using! (space t u pt.le hu).add
      (((hasDerivAt_id' u).const_add ((m+1)*t)).const_mul ε)
  have rr (u) (hu : u ∈ Icc r Y) : G r ≤ G u :=
    h (show (t,u) ∈ Icc 0 T ×ˢ Icc 0 Y from ⟨h₀,h₁.1.trans hu.1,hu.2⟩)
  have rr₁ : 0 ≤ Q t r+ε := right_deriv (sp r h₁.1) pr rr
  rcases h₁.1.eq_or_lt with eq|lt
  · rw [← eq] at t₂ rr₁
    nlinarith
  have rr₂ : D r ≤ 0 := left_deriv (sp r h₁.1) lt (fun u hu =>
    h (show (t,u) ∈ Icc 0 T ×ˢ Icc 0 Y from ⟨h₀,hu.1,hu.2.trans h₁.2⟩))
  have v : 0 ≤ R t r := second (fun u hu => sp u (lt.le.trans hu.1))
    ((two t r pt.le lt.le).add_const ε) (le_antisymm rr₂ rr₁) pr rr
  linarith [mul_nonneg hm rr₁,mul_nonneg lt.le v]
end BorderRank.Tripod.Capped.Rect.HeatFlow
