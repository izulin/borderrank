import BorderRank.Available
import BorderRank.FixedTheorems
import BorderRank.Widths

/-! # Every fixed strict shape over arbitrary base fields -/
noncomputable section
namespace BorderRank.Available
open Real Tripod Capped.Rect Filter Exceptional Finset MeasureTheory Characteristic
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1450000
universe u v

theorem fixed_shape_moment (av : Available) (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
      ∀ e : F →+* K, ∀ {a b c : ℝ}, Boxed R a b c →
      let s := curve a b c - max (a+b) (max (b+c) (c+a))
      0 < s ∧ ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x =
            1/((1+s*log r)*Fixed.overheadAt e a b c (2^j) r ^2)} (E j)) ∧
        ∀ M : ℕ, log (1+s*M)/s ≤ C*∑ j ∈ Icc 1 M, E j ∧
          (∑ j ∈ Icc 1 M, E j) ≤ C*(log (1+s*M)/s) := by
  obtain ⟨C,hc,h⟩ := BorderRank.fixed_shape_moment.{0,0} R hr
  refine ⟨C,hc,?_⟩
  intro F K _ _ _ e a b c p
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [Fixed.overheadAt,Fixed.product,geometricRank,batch_over,mm_over,batches_eq eq]
    using h G (RingHom.id L) p

theorem fixed_shape_theorem (av : Available) {a b c : ℝ} (p : Interior a b c) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
      ∀ e : F →+* K,
      let B (N : ℕ) := (geometricRank e (Fixed.product F a b c N):ℝ)
      let W (N : ℕ) := (N:ℝ)^curve a b c
      (∀ N : ℕ, N₀ ≤ N → W N * (log N)^((1:ℝ)/11550) ≤ B N) ∧
      (∀ᶠ N : ℕ in atTop, B N ≤ C * W N * √(log N)) ∧
      ∃ (L : ℝ) (P Q : ℕ → Prop), 0 < L ∧
        (∀ M : ℕ, 1 ≤ M → (1/2)*log ((M:ℝ)+1) ≤ ∑ j ∈ (Icc 1 M).filter P, 1/(j:ℝ)) ∧
        (∀ j : ℕ, 1 ≤ j → P j →
          W (2^j)*√(j:ℝ) ≤ L*B (2^j) ∧ B (2^j) ≤ L*W (2^j)*√(j:ℝ)) ∧
        Tendsto (fun M : ℕ => (((Icc 1 M).filter (fun j => ¬ Q j)).card:ℝ)/M) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, Q j →
          W (2^j)*(j:ℝ)^((1:ℝ)/2-ε) ≤ B (2^j) ∧ B (2^j) ≤ W (2^j)*(j:ℝ)^((1:ℝ)/2+ε)) := by
  obtain ⟨N₀,C,hc,h⟩ := BorderRank.fixed_shape_theorem.{0,0} p
  refine ⟨N₀,C,hc,?_⟩
  intro F K _ _ _ e
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [Fixed.product,geometricRank,mm_over,price_eq eq] using h G (RingHom.id L)

theorem typical_shapes (av : Available) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
        ∀ e : F →+* K,
        ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          let B := (geometricRank e (Fixed.product F a b c N):ℝ)
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤ B ∧
            B ≤ C * (N:ℝ)^(curve a b c) * √(log N) := by
  filter_upwards [BorderRank.typical_shapes.{0,0}] with p hp
  intro a b c hi F K _ _ _ e
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [Fixed.product,geometricRank,mm_over,price_eq eq] using hp hi G (RingHom.id L)

theorem typical_width (av : Available) (count : LineCount.{0}) :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {K : Type u} [Field K] [Infinite K],
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          br (mm K N N ⌈(N:ℝ)^β⌉₊) := by
  filter_upwards [one_parameter count] with β hβ
  intro h K _ _
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  simpa only [price_eq eq] using hβ h G

theorem common_width (av : Available) {K : Type u} [Field K] [Infinite K]
    {U : Set ℝ} {F : ℕ → ℝ}
    (hu : volume U ≠ 0) (pu : ∀ β ∈ U, 1/2 < β) (hf : ∀ N, 0 ≤ F N)
    (h : ∀ β ∈ U, ∃ A : ℝ, ∃ m : ℕ, ∀ N : ℕ, m ≤ N →
      (widthRank K N β:ℝ) ≤ widthPrice N β * (A*F N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ N : ℕ, m ≤ N → c*√(log N) ≤ F N := by
  obtain ⟨L,_,_,eq,G,_⟩ := av.atField K
  apply BorderRank.common_width G hu pu hf
  simpa only [widthRank,price_eq eq] using h

end BorderRank.Available
