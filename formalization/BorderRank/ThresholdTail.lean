import BorderRank.TailScale
import GrowResult
import GrowBelow

/-!
# Gaussian tail below the threshold, Appendix J

The thin product library proves the occupation tail and constructs
the ranked tensor. We use precision n² at scale n. The occupation
loss remains Gaussian, while integer and allocation losses drop to
1/n, including the sum over restarts.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank
namespace TailScale
open Filter Real ThinMatmul.Border ThinMatmul.Border.Grow
universe u

theorem uniform {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    ∀ᶠ n : ℝ in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ n →
      ∀ ρ : ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → ∀ (K : Type u) [Field K],
        Bound K ρ n (-d) (1+64*tail n d) := by
  obtain ⟨H,hH,build⟩ := supply.{u} hd hu
  obtain ⟨C,hC,base⟩ := sharp.{u} δ hd hu
  have grow := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1+1)
  filter_upwards [grow.eventually build,precision (le_refl (1:ℝ)) δ (4096*H) hd (by linarith),
    base,eventual_budget hd hC] with n run funds enough small
  obtain ⟨hn,le,lg,cap,fee,price,_⟩ := funds
  rw [rpow_one] at fee price
  have np : 0 < n := by linarith
  intro d dp dn ρ lo hi K _
  by_cases cut : tail n d ≤ 1/6
  · have h₀ : 0 ≤ H*(Rate.ell (n^((1:ℝ)+1)):ℝ)^3 := by
      have := zero_lt_one.trans_le hH
      positivity
    have bound := tail_small np dp cut
    have win := run n hn le lg (by linarith only [h₀,cap,bound,dn])
    have pay := price.trans
      (le_add_of_nonneg_left (exp_pos (-(d^2/(65536*n)))).le)
    exact win.deficit hd hn hH dn (by linarith only [cap,bound]) le pay cut
      (add_le_add le_rfl fee) ρ lo hi K
  obtain ⟨r,rank,cost⟩ := enough ρ lo hi K
  refine ⟨r,rank.transfer (crop K le_rfl le_rfl ?_),cost.trans ?_⟩
  · exact Nat.ceil_mono (Fine.mono (by linarith))
  · exact mul_le_mul_of_nonneg_right (by linarith only [small.2.2.2,cut]) (Fine.pos _).le

end TailScale
open Real Filter TailScale
universe u

/-- The two-sided form of the estimate below the threshold, with
an explicit Gaussian coefficient and an absolute multiplicative constant. -/
theorem threshold_tail (M : ℝ) (hm : 1 ≤ M) :
    ∃ c W : ℝ, 0 < c ∧ ∀ {K : Type u} [Field K] [Infinite K] (U V N : ℕ),
      0 < N → N ≤ V → 1 < V → V ≤ U →
      let x := log U
      let y := log V
      let w := x+y
      x ≤ M*y → W ≤ w → ∀ u : ℝ, 1 ≤ u → log N ≤ x*y/w-u*y/√w →
        (U:ℝ)*V ≤ br (mm K U V N) ∧
        (br (mm K U V N):ℝ) ≤ (U:ℝ)*V*(1+128*(exp (-(c*u^2))+1/w)) := by
  obtain ⟨hd,hu⟩ := base_bounds hm
  obtain ⟨L,available⟩ := eventually_atTop.mp (uniform.{u} hd hu)
  refine ⟨TailScale.rate M,max 1 (L*(2*log 2)),TailScale.rate_pos hm,?_⟩
  intro K _ _ U V N pn nv vh vu x y w ratio big u pu hz
  have pv : 0 < V := by omega
  have pU : 0 < U := by omega
  have py : 0 < y := log_pos (by exact_mod_cast vh)
  have hx : y ≤ x := log_le_log (by positivity) (by exact_mod_cast vu)
  obtain ⟨pw,hL⟩ := large big
  obtain ⟨dp,dn⟩ := deficit_bounds py hx (w:=w) rfl pu hz
  obtain ⟨lo,hi⟩ := aspect hm py hx ratio (w:=w) rfl
  obtain ⟨r,rank,cost⟩ := available _ hL _ dp dn _ lo hi K
  obtain ⟨a,b,c,d⟩ := dimensions pU pv pn (x:=x) (y:=y) (w:=w) rfl rfl rfl pw hz
  unfold ThinMatmul.Border.Fine.size ThinMatmul.Border.Fine.left ThinMatmul.Border.Fine.right ThinMatmul.Border.Fine.pow at rank
  unfold ThinMatmul.Border.Fine.pow at cost
  rw [a,b] at rank
  rw [d] at cost
  have bound : br (mm K U V N) ≤ r :=
    br_le (ofThin_ranked (rank.transfer (ThinMatmul.Border.crop K le_rfl le_rfl c)))
  constructor
  · have h := flatten_ab K 1 U V N pn
    rw [br_one,one_mul] at h
    exact_mod_cast h
  · refine (Nat.cast_le.mpr bound).trans (cost.trans ?_)
    rw [mul_comm ((U:ℝ)*V)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [deficit_tail hm py hx ratio (w:=w) rfl u]

end BorderRank
