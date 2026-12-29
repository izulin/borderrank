import BorderRank.FixedLower
import BorderRank.FlowPolicies
import BorderRank.FlowAdvance
import BorderRank.ExceptionalPlane

/-! # Fixed shapes, Theorems 4.1 to 4.3
All bounds concern the integer product obtained by rounding the three
real powers up separately. The moments use the exact price of that product.
For every base field the rank is evaluated after scalar extension. -/
noncomputable section
namespace BorderRank
open Real Tripod Capped.Rect Filter Exceptional Finset MeasureTheory
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v

namespace Fixed
variable {a b c : ℝ} {F : Type v} {K : Type u} [Field F] [Field K]

def product (F : Type v) [Field F] (a b c : ℝ) (N : ℕ) :=
  mm F ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊

def priceAt (a b c : ℝ) (N : ℕ) :=
  exp (Capped.Rect.price (log (⌈(N:ℝ)^a⌉₊:ℝ)) (log (⌈(N:ℝ)^b⌉₊:ℝ)) (log (⌈(N:ℝ)^c⌉₊:ℝ)))

def overheadAt (e : F →+* K) (a b c : ℝ) (N r : ℕ) :=
  (geometricRank e (batch r (product F a b c N)):ℝ)/(r*priceAt a b c N)

theorem round_eq (e : F →+* K) (a b c : ℝ) (j r : ℕ) :
    overheadAt e a b c (2^j) r = normalized K a b c j r := by
  simp only [overheadAt,geometricRank,batch_over,product,mm_over,priceAt,Capped.Rect.normalized,
    Capped.Rect.rounded,atRank,sizeAt_eq,Nat.cast_pow,Nat.cast_ofNat]

theorem ideal_rank (e : F →+* K) (a b c : ℝ) (j : ℕ) :
    (geometricRank e (product F a b c (2^j)):ℝ) = ((2:ℝ)^j)^curve a b c * H K a b c j 1 := by
  simp only [geometricRank,product,mm_over,Nat.cast_pow,Nat.cast_ofNat,H,atRank,br_one,
    sizeAt_eq,ideal_eq,Nat.cast_one,one_mul]
  field_simp

theorem candidates (e : F →+* K) (a b c : ℝ) (j : ℕ) :
    {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x =
      1/((1+surplus a b c*log r)*overheadAt e a b c (2^j) r ^2)} =
    {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x =
      Density.reciprocal (surplus a b c) 1 (normalized K a b c) j r} := by
  ext x
  simp only [Set.mem_ofPred_eq,round_eq]
  apply exists_congr
  intro r
  have eq (hr : 1 ≤ r) :
      Density.reciprocal (surplus a b c) 1 (normalized K a b c) j r =
      1 / ((1+surplus a b c*log r)*normalized K a b c j r ^ 2) := by
    simp [Density.reciprocal,Density.excess,max_eq_right (log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr))]
  constructor
  · rintro ⟨hr,rfl⟩
    exact ⟨hr,(eq hr).symm⟩
  rintro ⟨hr,rfl⟩
  exact ⟨hr,eq hr⟩

theorem policy : Policies := HeatFlow.policies HeatFlow.advance

end Fixed

/-- Theorem 4.3(i), the uniform two-sided moment. The constants cover the
whole strict part of [1/R,R]³ and do not require a lower bound on the slack. -/
theorem fixed_shape_moment (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
      Geometry K → ∀ e : F →+* K, ∀ {a b c : ℝ}, Boxed R a b c →
      let s := curve a b c - max (a+b) (max (b+c) (c+a))
      0 < s ∧ ∃ E : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsGreatest
          {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x =
            1/((1+s*log r)*Fixed.overheadAt e a b c (2^j) r ^2)} (E j)) ∧
        ∀ M : ℕ, log (1+s*M)/s ≤ C*∑ j ∈ Icc 1 M, E j ∧
          (∑ j ∈ Icc 1 M, E j) ≤ C*(log (1+s*M)/s) := by
  obtain ⟨C,D,hc,_,run⟩ := Capped.Rect.moments.{u} Fixed.policy R hr
  refine ⟨C,hc,?_⟩
  intro F K _ _ _ G e a b c p s
  have z := run G p
  obtain ⟨E,F',_,hmax,hs⟩ := z.peaks
  refine ⟨z.positive,F',?_,?_⟩
  · intro j hj
    rw [show s = surplus a b c from rfl,Fixed.candidates e]
    exact hmax j hj
  intro M
  obtain ⟨lo,cmp,hi⟩ := hs M
  have eq : Density.ray (surplus a b c) 1 M = log (1+s*M)/s := by
    unfold Density.ray
    change (1:ℝ)^2 / s * log (1+s*M/1^2) = _
    simp only [one_pow,inv_one,one_mul,mul_comm,div_eq_mul_inv]
  rw [eq] at lo hi
  exact ⟨lo.trans (mul_le_mul_of_nonneg_left cmp hc.le),hi⟩

/-- Fixed strict shapes. The lower bound for every sufficiently large N has
unit leading coefficient. The two density sets are in the index j = log₂ N. -/
theorem fixed_shape_theorem {a b c : ℝ} (p : Interior a b c) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
      Geometry K → ∀ e : F →+* K,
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
  obtain ⟨C,hc,up⟩ := fixed_upper.{u} p
  obtain ⟨N₀,low⟩ := Fixed.lower.{u} p
  refine ⟨N₀,C,hc,?_⟩
  intro F K _ _ _ G e B W
  obtain ⟨L,P,Q,hl,hp,logarithmic,hq,natural⟩ := Capped.Rect.fixed Fixed.policy G p
  have eq (j : ℕ) : B (2^j) = W (2^j)*H K a b c j 1 := by
    simp only [B,W,Fixed.ideal_rank,Nat.cast_pow,Nat.cast_ofNat]
  have pos (j : ℕ) : 0 ≤ W (2^j) := by unfold W;positivity
  refine ⟨?_,?_,L,P,Q,hl,hp,?_,hq,?_⟩
  · intro N hn
    simp only [B,W,Fixed.product,geometricRank,mm_over]
    exact low G N hn
  · simp only [B,W,Fixed.product,geometricRank,mm_over]
    exact up (K:=K)
  · intro j hj hj'
    rw [eq]
    obtain ⟨l,r⟩ := logarithmic j hj hj'
    constructor
    · rw [mul_left_comm L];exact mul_le_mul_of_nonneg_left l (pos j)
    rw [mul_comm L,mul_assoc]
    exact mul_le_mul_of_nonneg_left r (pos j)
  · intro ε hε
    filter_upwards [natural ε hε] with j hj h
    rw [eq]
    exact ⟨mul_le_mul_of_nonneg_left (hj h).1 (pos j),mul_le_mul_of_nonneg_left (hj h).2 (pos j)⟩

/-- Theorem 4.3(ii). The exceptional set is independent of both fields. -/
theorem typical_shapes :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {F : Type v} {K : Type u} [Field F] [Field K] [Infinite K],
        Geometry K → ∀ e : F →+* K,
        ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          let B := (geometricRank e (Fixed.product F a b c N):ℝ)
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤ B ∧
            B ≤ C * (N:ℝ)^(curve a b c) * √(log N) := by
  filter_upwards [two_parameter Planar.count.{u}] with p hp
  intro a b c h F K _ _ _ G e
  simp only [Fixed.product,geometricRank,mm_over]
  exact hp h G

end BorderRank
