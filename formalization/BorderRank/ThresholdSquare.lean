import BorderRank.ThinThreshold
import BorderRank.TripodGap

/-! The square-root threshold in the original orientation. The
upper estimate follows from the sharp thin multiplication theorem.
The lower estimate uses the moving contact at the threshold. -/

set_option autoImplicit false
noncomputable section
namespace BorderRank
open Real Filter Tripod.Moving
universe u

theorem square_root_upper (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K] [Infinite K],
      (br (mm K N ⌈√(N:ℝ)⌉₊ N):ℝ) ≤ (2+ε)*(N:ℝ)^2 := by
  obtain ⟨C,_,b⟩ := ThinMatmul.Border.Grow.border_square.{u}
  filter_upwards [eventually_ge_atTop 2,
    ((ThinMatmul.Border.Grow.error_tendsto C).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds h)] with N hn ht
  intro K _ _
  obtain ⟨r,rank,cost⟩ := b N hn _ le_rfl K
  have ub : br (mm K N N ⌈√(N:ℝ)⌉₊) ≤ r := br_le (ofThin_ranked rank)
  have rot := rotate_eq K 1 N N ⌈√(N:ℝ)⌉₊
  rw [br_one,br_one] at rot
  rw [rot]
  exact (Nat.cast_le.mpr ub).trans (cost.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht.le) (sq_nonneg _)))

theorem square_root_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ {K : Type u} [Field K] [Infinite K] (G : Geometry K),
        (∀ h, Control (G.point h)) →
          (1+δ)*(N:ℝ)^2 ≤ br (mm K N ⌈√(N:ℝ)⌉₊ N) ∧
          (br (mm K N ⌈√(N:ℝ)⌉₊ N):ℝ) ≤ (2+ε)*(N:ℝ)^2 := by
  have gp := gap_pos
  refine ⟨exp (gap/4)-1,sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)),?_⟩
  intro ε hp
  have lg : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [square_root_upper.{u} ε hp,eventually_gt_atTop 1,
    lg.eventually (eventually_ge_atTop (cutoff 1))] with N up hn hlg
  intro K _ _ G ctl
  refine ⟨?_,up⟩
  have hN : 0 < N := by omega
  have pn : 0 < (N:ℝ) := by positivity
  have py : 0 < log N := log_pos (by exact_mod_cast hn)
  have large : cutoff 1 ≤ log N + log N := hlg.trans (le_add_of_nonneg_right py.le)
  obtain ⟨hw,hy,hd⟩ := scale (M:=1) le_rfl py (by linarith : log N ≤ 1*log N) rfl large
  have hc : 0 < ⌈√(N:ℝ)⌉₊ := Nat.ceil_pos.mpr (sqrt_pos.mpr pn)
  have hz : log N * log N / (log N + log N) - gap*log N/√(log N + log N)
      ≤ log ⌈√(N:ℝ)⌉₊ := by
    refine le_trans ?_ (log_le_log (sqrt_pos.mpr pn) (Nat.le_ceil _))
    rw [log_sqrt pn.le]
    refine (sub_le_self _ (by positivity)).trans ?_
    field_simp
    linarith
  have low := window G ctl hN hN hc rfl rfl rfl hw hy le_rfl hz hd
  have rot := rotate_eq K 1 N N ⌈√(N:ℝ)⌉₊
  rw [br_one,br_one] at rot
  rw [rot]
  rw [exp_add,exp_add,exp_log pn] at low
  linarith only [low]

end BorderRank
