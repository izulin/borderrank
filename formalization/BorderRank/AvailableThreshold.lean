import BorderRank.AvailableCurves

/-! # The square-root threshold with the explicit upper constant -/
noncomputable section
namespace BorderRank.Available
open Real Tripod Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

theorem price_floor {N m : ℕ} (hN : 1 < N) (hm : 1 < m) :
    (N:ℝ)^2 ≤ exp (logPrice N N m) := by
  have p : 0 < log N := log_pos (by exact_mod_cast hN)
  have q : 0 < log m := log_pos (by exact_mod_cast hm)
  rw [← exp_log (by positivity : 0 < (N:ℝ)^2),log_pow,exp_le_exp]
  norm_num
  unfold logPrice
  split
  · rw [curve,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (log N * (log N-2*log m))]
  linarith

theorem threshold (av : Available) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K] [Infinite K],
        (1+δ)*(N:ℝ)^2 ≤ br (mm K N ⌈√(N:ℝ)⌉₊ N) ∧
        (br (mm K N ⌈√(N:ℝ)⌉₊ N):ℝ) ≤ (2+ε)*(N:ℝ)^2 := by
  obtain ⟨c,δ,hc,hd,h⟩ := av.threshold_lower.{u}
  obtain ⟨W,hw⟩ := h 1 le_rfl
  obtain ⟨C,_,bound⟩ := ThinMatmul.Border.Grow.border_square.{u}
  refine ⟨δ,hd,?_⟩
  intro ε hε
  have lim := (ThinMatmul.Border.Grow.error_tendsto C).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,lim.eventually (gt_mem_nhds hε),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop W)] with N hn err nw
  intro K _ _
  let m := ⌈√(N:ℝ)⌉₊
  have ln : 0 < log N := log_pos (by exact_mod_cast hn)
  have pn : (1:ℝ) < N := by exact_mod_cast hn
  have le : √(N:ℝ) ≤ m := Nat.le_ceil _
  have mp : 1 < m := by
    have g : 1 < √(N:ℝ) := (lt_sqrt (by norm_num)).mpr (by simpa using pn)
    have g := g.trans_le le
    exact_mod_cast g
  have mn : m ≤ N := Nat.ceil_le.mpr
    (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ pn.le (by decide)⟩)
  have lg : log N/2 ≤ log m := by
    rw [← Real.log_sqrt (by positivity)]
    exact log_le_log (by positivity) le
  have mid : log N * log N / (log N + log N) = log N / 2 := by field_simp;ring
  have lo := hw (K:=K) N N m (by omega) mn hn le_rfl (by simp) (by change W ≤ log N at nw;linarith) (by
    rw [mid];exact (sub_le_self _ (by positivity)).trans lg)
  have eq := rotate_eq K 1 N N m
  simp only [br_one] at eq
  change _ ≤ (br (mm K N m N):ℝ) ∧ (br (mm K N m N):ℝ) ≤ _
  rw [eq]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (price_floor hn mp) (by positivity)) lo,?_⟩
  obtain ⟨r,hr,hb⟩ := bound N hn m le_rfl K
  have rank : br (mm K N N m) ≤ r := br_le (ofThin_ranked hr)
  apply (Nat.cast_le.mpr rank).trans
  exact hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right err.le _) (sq_nonneg _))

end BorderRank.Available
