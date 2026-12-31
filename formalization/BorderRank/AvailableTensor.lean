import BorderRank.AvailableRotate
import BorderRank.AvailableOverFields

/-! # Spectral estimates for actual tensor degenerations

The spectral estimates are uniform in all arm lengths. In the symmetric
case the reciprocal bound applies to every contact point. -/
noncomputable section
namespace BorderRank
open Tripod Real Density Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms}

omit [Infinite K] in
theorem Spectrum.price_iff (s : Spectrum K) {T : Tensor K} :
    0 < s.f T ↔ T.val ≠ 0 := by
  constructor
  · intro h e
    have z : T = ⟨T.shape,0⟩ := congrArg (Tensor.mk T.shape) e
    exact h.ne' ((congrArg s.f z).trans (s.zero _))
  intro h
  obtain ⟨i,j,k,hv⟩ : ∃ i j k, T.val i j k ≠ 0 := by
    by_contra! eq
    exact h (funext fun i => funext fun j => funext (eq i j))
  have e : T ⊵ unitTensor K 1 := by
    refine Deg.exactImage
      ⟨fun _ a => (T.val i j k)⁻¹ * point i a, fun _ => point j,fun _ => point k⟩ ?_
    funext a b c
    simp only [Maps.act,point_sum,mul_assoc,← mul_sum]
    rw [inv_mul_cancel₀ hv]
    simp [Subsingleton.elim a b,Subsingleton.elim b c]
  exact zero_lt_one.trans_le (by simpa only [s.diag,Nat.cast_one] using s.mono e)

theorem Escapes.compress {s : Contact K h} (e : Escapes s) :
    (∀ {r : ℕ} {X Y : Tensor K}, 0 < r → X.val ≠ 0 → Y.val ≠ 0 → batch r X ⊵ Y →
      escapeFactor * (1 + h.A*h.rho*log r/(s.gap Y)^2)^exponent ≤ r*s.f X / s.f Y) ∧
    (∀ r : ℕ, 0 < r → ∃ (m : ℕ) (Z : Tensor K), 0 < m ∧
      0 < s.f Z ∧ batch r (square K m) ⊵ Z ∧
      r*s.f (square K m) ≤ labelFactor*s.f Z ∧
      s.gap Z ≤ labelFactor * (1+h.A*√(log r))) := by
  constructor
  · intro r X Y hr hx hy deg
    exact e (X:=X) (V:=Y) hr (s.price_iff.mpr hx) (s.price_iff.mpr hy) (deg.trans (Deg.unone _))
  intro r hr
  obtain ⟨_,Z,⟨m,hm,rfl⟩,_,hz,c,l,g⟩ := labels_square s s.semidirect r hr
  exact ⟨m,Z,hm,hz,Deg.trans c (Deg.one _),l,g⟩

theorem conversions :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K]
      {h : Arms} (s : Contact K h), Escapes s →
      ∀ {a b : ℕ} {X Y : Tensor K}, 0 < a → 0 < b →
      X.val ≠ 0 → Y.val ≠ 0 → Conv a X b Y →
      let η := a*s.f X/(b*s.f Y)
      let d := s.gap Y + h.A*√(log b)
      conversionFactor exponent escapeFactor labelFactor *
        (1 + h.A^2*log a / d^2)^exponent ≤ η ∧
      (b ≤ a → s.f Y = center h Y →
        (1+l*(log ((a:ℝ)/b)/(1/h.A^2+log b)))^exponent ≤ η) := by
  obtain ⟨l,hl,t⟩ := strict_conversion.{max 1 u} exp_pos_tripod escapeFactor_pos labelFactor_pos
  refine ⟨l,hl,?_⟩
  intro K _ _ h s e a b X Y pa pb hx hy c η d
  have x := s.price_iff.mpr hx
  have y := s.price_iff.mpr hy
  have lab := labels s s.semidirect
  refine ⟨s.system.conversion h.Apos h.A_le_rho exp_pos_tripod escapeFactor_pos
    labelFactor_pos e lab (X:=X) (Y:=Y) pa pb x y c,?_⟩
  intro l eq
  refine t s.system h.Apos h.A_le_rho e lab (X:=X) (Y:=Y) pb l x y c ?_
  change s.gap Y = 1
  rw [Contact.gap,← eq,div_self y.ne',log_one,add_zero]

namespace Manuscript

def unitCost (K : Type u) [Field K] (a j r : ℕ) :=
  √(1 + max 0 (log ((r:ℝ)/a))) * overhead K j r

theorem reciprocal_cost {K : Type u} [Field K] (a j r : ℕ) :
    reciprocal 1 a (overhead K) j r = 1/(unitCost K a j r)^2 := by
  rw [reciprocal,one_mul,unitCost,mul_pow,excess,sq_sqrt (by positivity)]

omit [Infinite K] in
theorem price_pos (s : Contact K symmetric) (a j r : ℕ) (hr : 1 ≤ r) :
    0 < unitCost K a j r := by
  have ho := zero_lt_one.trans_le (s.overhead_ge j r hr)
  unfold unitCost
  positivity

/-- Theorem 3.1, including attainment of the minimum without a batch cap. -/
theorem trade :
    ∃ L : ℝ, 0 < L ∧ ∀ {K : Type u} [Field K] [Infinite K]
      (s : Contact K symmetric) {X Y : Tensor K} {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      X.val ≠ 0 → Y.val ≠ 0 → Conv a X b Y →
      let η := a*s.f X/(b*s.f Y)
      let d := s.gap Y + symmetric.A*√(log b)
      ∃ C : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → IsLeast {x | ∃ r : ℕ, 1 ≤ r ∧ x = unitCost K a j r} (C j)) ∧
        ∀ J M : ℕ, 1 ≤ J →
          ∑ j ∈ Ico J (J+M), 1/(C j)^2 ≤ L*η^2*d^2 * log (2+M/d^2) := by
  obtain ⟨L,pL,h⟩ := trade_contacts.{u}
  refine ⟨L,pL,?_⟩
  intro K _ _ s X Y a b ha hb hx hy c η d
  obtain ⟨E,he,hm⟩ := h s ha hb (s.price_iff.mpr hx) (s.price_iff.mpr hy) c
  have witness (j : ℕ) (hj : 1 ≤ j) :
      ∃ r : ℕ, 1 ≤ r ∧ E j = 1 / (unitCost K a j r)^2 := by
    obtain ⟨r,hr,eq⟩ := (he j hj).1
    exact ⟨r,hr,eq.trans (reciprocal_cost a j r)⟩
  choose! r hr eq using witness
  refine ⟨fun j => unitCost K a j (r j),?_,?_⟩
  · intro j hj
    refine ⟨⟨r j,hr j hj,rfl⟩,?_⟩
    rintro z ⟨i,hi,rfl⟩
    have f := (he j hj).2 (show reciprocal 1 a (overhead K) j i ∈ _ from ⟨i,hi,rfl⟩)
    rw [eq j hj,reciprocal_cost] at f
    have p := price_pos s a j _ (hr j hj)
    have q := price_pos s a j i hi
    by_contra! l
    exact (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ l q.le (by decide : 2 ≠ 0))).not_ge f
  intro J M hp
  refine (sum_congr rfl (fun j h => (eq j (hp.trans (mem_Ico.mp h).1)).symm)).le.trans
    ((hm J M hp).trans ?_)
  change L*η^2*ray 1 d M ≤ _
  rw [ray,div_one,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)

end Manuscript
end BorderRank
