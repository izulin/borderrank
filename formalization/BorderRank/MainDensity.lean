import BorderRank.Square
import BorderRank.StopGrid

/-! Quantifiers of the density assertions in §1.  The exceptional set
is chosen once, simultaneously for every tolerance and every batch size.
The numerical stopping estimate has no field parameters. -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Capped Real Filter Density Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

def SquareDensity (K : Type u) [Field K] : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (((Icc 1 M).filter (fun j => ¬ Good (overhead K) j (loss j))).card:ℝ)
       ≤ C * M / loss M) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, Good (overhead K) j (loss j) →
      (∀ r : ℕ, 1 ≤ r → (j:ℝ)^((1:ℝ)/2 - ε) ≤ √(1 + log r) * overhead K j r) ∧
      (j:ℝ)^((1:ℝ)/2 - ε) ≤ overhead K j 1 ∧
        overhead K j 1 ≤ (j:ℝ)^((1:ℝ)/2 + ε)) ∧
  (∃ L : ℝ, 0 < L ∧ ∀ T : ℕ, 1 ≤ T →
    9 * T ≤ 10 * ((Icc 1 T).filter fun k =>
      9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good (overhead K) j L).card).card)

variable {K : Type u} [Field K] [Infinite K] {B C : ℝ}

theorem Contact.density (s : Contact K symmetric) (hc : 0 ≤ C)
    (hm : ∀ J M : ℕ, 1 ≤ J →
      ∑ j ∈ Ico J (J+M), 1 / overhead K j 1 ^ 2 ≤ C * log (1+M)) :
    SquareDensity K := by
  obtain ⟨D,hd,upper⟩ := powers_upper.{u}
  have hu := upper (K:=K)
  have hh (j r : ℕ) (_ : 1 ≤ j) (hr : 1 ≤ r) := s.overhead_ge j r hr
  have hs := shift_from_cost (a := 1) le_rfl rate_pos zero_lt_one hd.le
    (fun j _ => le_refl (overhead K j 1)) hh
    (fun i hi => (hu i hi).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by simp)) hd.le)) (normalized_substitution K le_rfl)
  obtain ⟨E,hE,hM⟩ := square_moment rate_pos hc hh hm hs
  have hw := rate_pos
  refine ⟨⟨_,?_,fun _ h => natural_exception_bound hE (by positivity) hM h⟩,
    fun _ h => exponent_sandwich D ?_ h,s.dyadic_density hc hd.le hu hm⟩
  · positivity
  filter_upwards [eventually_ge_atTop 1] with j hj using hu j hj

def stopCost (B : ℝ) := B * separation B ^ 2 * (4*labelFactor)^2

theorem stopCost_nonneg (hb : 1 ≤ B) : 0 ≤ stopCost B :=
  mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

theorem Geometry.moment (G : Geometry K) (hb : 1 ≤ B) (t : Targeting B) :
    (G.point symmetric).Capped (stopCost B) :=
  capped_of _ (G.li _) (mul_nonneg (by linarith) (sq_nonneg _)) (net hb t)

theorem Geometry.density (G : Geometry K) (hb : 1 ≤ B) (t : Targeting B) :
    SquareDensity K :=
  (G.point symmetric).density (stopCost_nonneg hb)
    ((G.point symmetric).capped_identity (G.moment hb t))

end BorderRank
