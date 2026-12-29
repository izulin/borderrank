import BorderRank.SteeringDeliver
import BorderRank.Trade

/-! The every-size assertions of Theorem 1.1. -/
noncomputable section
namespace BorderRank
open Real Steering
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

/-- The construction is independent of any spectral hypotheses. -/
theorem square_upper : ∃ C : ℝ, 0 < C ∧ ∃ N₀, SquareUpper.{u} C N₀ := by
  let k := max 200 ⌈GoodPath.minimumScale⌉₊
  let d := max 1000000 ⌈Frame.cost (Move.rate (1/6/8)/2)⌉₊
  have hk : 200 ≤ k := le_max_left _ _
  have hr := Clock.large hk
  have low : GoodPath.minimumScale ≤ (Clock.R k:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((le_max_right _ _).trans
      (show k ≤ Clock.R k by omega))
  have hd : Frame.cost (Move.rate (1/6/8)/2) ≤ (d:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hs : 1 ≤ (Clock.R k:ℝ)*log 2 := by
    have e := GoodPath.R_lower hk
    linarith [mul_le_mul_of_nonneg_left Clock.logtwo.1 (Nat.cast_nonneg (Clock.R k))]
  apply uniform (m := 2*Clock.R k) (C := Frame.budget 11000000 d)
      (B := Frame.margin k d 11000000) hs
  intro F _ _ n hn
  obtain ⟨a,w,o,H,K,hh,hk,hw,ha,hg,r⟩ := Frame.deliver F n k d 11000000 hn hk
    (le_max_left _ _) hd le_rfl low
  exact ⟨⟨H,K,a,w,o,hh,hk,hw,fun i _ => ha i,hg,ofThin_ranked r⟩⟩

/-- The same c,C and threshold work over all coefficient fields in a
given universe. For the lower bound the arithmetic tensor geometry
input is explicit. -/
theorem square_bounds :
    ∃ c C : ℝ, (1:ℝ)/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ {K : Type u} [Field K] [Infinite K], Geometry K → ∀ N : ℕ, N₀ ≤ N →
        (N:ℝ)^(9/4:ℝ) * log (N:ℝ)^c ≤ br (square K N) ∧
        (br (square K N):ℝ) ≤ C*(N:ℝ)^(9/4:ℝ)*√(log N) := by
  obtain ⟨C,hC,n,u⟩ := square_upper.{u}
  obtain ⟨c,hc,m,v⟩ := Geometry.square_lower.{u}
  exact ⟨c,C,hc,hC,max m n,fun g N h =>
    ⟨(v g N ((le_max_left _ _).trans h)).1, u N ((le_max_right _ _).trans h)⟩⟩

theorem powers_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ {K : Type u} [Field K] [Infinite K], DyadicUpper K B := by
  obtain ⟨C,hC,_,u⟩ := square_upper.{u}
  exact dyadic_upper hC u

end BorderRank
