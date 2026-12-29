import BorderRank.AvailableCurves
import BorderRank.AvailableClosure

/-! The quantitative example following Theorem 4.5, for arbitrary
real endpoints of the size interval and arbitrary base fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BorderRank.Available
open Real Filter Finset Tracking
open scoped Classical
universe u

theorem quarter (av : Available) (K : Type u) [Field K] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico ⌈logb 2 X⌉₊ ⌈logb 2 (X^2)⌉₊).filter (fun j : ℕ =>
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ √(j:ℝ) ∧
          (borderRank (batch r (mm K (2^j) (width (3/4) (2^j)) (2^j))):ℝ) ≤
            u * (r * price (3/4) (2^j) * (log ((2:ℝ)^j))^((1:ℝ)/4)))).card ≤
        D*u*log X := by
  obtain ⟨C,hC,e⟩ := av.curve_count (K:=AlgebraicClosure K) (α:=3/4) (C:=1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp e
  have l : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*C/log 2,by positivity,?_⟩
  filter_upwards [(tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (max (m:ℝ) 1))] with X hp
  intro u hu
  let M := ⌈logb 2 X⌉₊
  have pl := le_trans (le_max_right ..) hp
  have hM : m ≤ M := Nat.cast_le.mp (((le_max_left ..).trans hp).trans (Nat.le_ceil _))
  have ne : ⌈logb 2 (X^2)⌉₊ ≤ 2*M := by
    rw [Nat.ceil_le,logb_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have up : (M:ℝ) ≤ 2*logb 2 X := by
    linarith only [pl,Nat.ceil_lt_add_one (show 0 ≤ logb 2 X by linarith only [pl])]
  refine le_trans ?_ ((hm M hM u hu).trans ((mul_le_mul_of_nonneg_left up
    (show 0 ≤ C*u by positivity)).trans_eq (by unfold logb;ring)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨pj,r,pr,cr,hj⟩ := mem_filter.mp hj
  rw [borderRank_batch] at hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp pj).1,(mem_Ico.mp pj).2.trans_le ne⟩,
    r,pr,?_,?_⟩
  · rwa [cap,show (2:ℝ)-2*(3/4)=1/2 by norm_num,one_mul,← sqrt_eq_rpow]
  rw [show (3:ℝ)/4-1/2 = 1/4 by norm_num]
  exact hj

end BorderRank.Available
