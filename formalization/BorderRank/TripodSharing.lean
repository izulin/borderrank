import BorderRank.TripodSpacing
import BorderRank.TripodOffsets
import BorderRank.TripodLaurent

/-! Sharing scalar multiplications, including the unpadded case used
with a common input. The simultaneous inequality applies to maps.
Closedness supplies maps approximating each prescribed target price. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {n : ℕ}

theorem packing [Infinite K] (s : Spectrum K) (W : Tensor K)
    (A : Fin n → Format) (L : Fin n → ℝ) (p : ∀ i, 0 ≤ L i)
    (approach : ∀ δ : ℝ, 0 < δ → ∃ f : ∀ i, Maps K W.shape (A i),
      (∀ i, L i - δ < s.f (W.image (f i))) ∧
      ∀ i j k : Fin n, j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) →
        s.f (mixed W f i j k) ≤ (L i + L j + L k) * (1/16:ℝ)^((i.val-j.val)+(i.val-k.val))) :
    ∑ i, L i ≤ 2*s.f W := by
  by_contra! gt
  let δ := ((∑ i,L i)/2 - s.f W)/(n+1)
  have d : 0 < δ := div_pos (by linarith) (by positivity)
  have e : δ*(n+1) = (∑ i,L i)/2 - s.f W :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨f,near,cost⟩ := approach δ d
  have first : (∑ i,L i) - n * δ ≤ ∑ i,s.f (W.image (f i)) := by
    simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      using sum_le_sum (s:=univ) (fun i _ => (near i).le)
  have last : (∑ i, s.f (W.image (f i))) ≤ s.f W + (∑ i,L i)/2 := by
    refine (simultaneous s W f).trans (add_le_add le_rfl (le_trans ?_ (offset_sum L p)))
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    split
    · exact cost i j k ‹_›
    exact le_rfl
  linarith only [e,d,first,last]

theorem dimensions (s : Contact K h) (T : Fin n → Tensor K) (q X Y Z : Fin n → ℝ) (Q : ℝ)
    (pay : ∀ i, q i ≤ s.f (T i)) (pq : ∀ i, 0 < q i)
    (x : ∀ i, (Fintype.card (T i).shape.X : ℝ)^h.X ≤ X i)
    (y : ∀ i, (Fintype.card (T i).shape.Y : ℝ)^h.Y ≤ Y i)
    (z : ∀ i, (Fintype.card (T i).shape.Z : ℝ)^h.Z ≤ Z i)
    (bound : ∀ i, X i*Y i*Z i ≤ Q*q i) (a : Fin n) :
    (∀ i, 0 ≤ X i) ∧ (∀ i, 0 ≤ Y i) ∧ (∀ i, 0 ≤ Z i) ∧ 1 ≤ Q := by
  have px : ∀ i, 0 ≤ X i := fun i => (Real.rpow_nonneg (by positivity) _).trans (x i)
  have py : ∀ i, 0 ≤ Y i := fun i => (Real.rpow_nonneg (by positivity) _).trans (y i)
  have pz : ∀ i, 0 ≤ Z i := fun i => (Real.rpow_nonneg (by positivity) _).trans (z i)
  refine ⟨px,py,pz,le_of_mul_le_mul_right ?_ (pq a)⟩
  rw [one_mul]
  refine (pay a).trans ((s.bound _).trans (le_trans ?_ (bound a)))
  unfold center
  have := px a
  have := py a
  have := pz a
  gcongr
  · exact x a
  · exact y a
  · exact z a

/-- If the same source suffices for each target, a simple spacing rule
on just two leg dimensions gives a bound independent of the list length. -/
theorem equal [Infinite K] (s : Contact K h) (W : Tensor K) (T : Fin n → Tensor K)
    (q X Y Z : Fin n → ℝ) (Q : ℝ)
    (target : ∀ i, W ⊵ T i) (pay : ∀ i, q i ≤ s.f (T i)) (pq : ∀ i, 0 < q i)
    (x : ∀ i, (Fintype.card (T i).shape.X : ℝ)^h.X ≤ X i)
    (y : ∀ i, (Fintype.card (T i).shape.Y : ℝ)^h.Y ≤ Y i)
    (z : ∀ i, (Fintype.card (T i).shape.Z : ℝ)^h.Z ≤ Z i)
    (bound : ∀ i, X i*Y i*Z i ≤ Q*q i)
    (sy : Spaced Q Y) (sz : Spaced Q Z) :
    ∑ i, q i ≤ 2*s.f W := by
  refine packing s.toSpectrum W (fun i => (T i).shape) q (fun i => (pq i).le) ?_
  intro δ d
  choose f hf using fun i => s.approx (target i) ((sub_lt_self (q i) d).trans_le (pay i))
  refine ⟨f,hf,?_⟩
  intro i j k e
  obtain ⟨px,py,pz,hq⟩ := dimensions s T q X Y Z Q pay pq x y z bound i
  refine (s.bound _).trans (le_trans ?_ ((cross px py pz (fun a => (pq a).le) hq bound sy sz e).trans ?_))
  · change (Fintype.card (T i).shape.X : ℝ)^h.X * (Fintype.card (T j).shape.Y : ℝ)^h.Y *
      (Fintype.card (T k).shape.Z : ℝ)^h.Z ≤ _
    have := px i
    have := py j
    have := pz k
    gcongr
    · exact x i
    · exact y j
    · exact z k
  exact mul_le_mul_of_nonneg_right (by linarith [pq j,pq k]) (by positivity)

end BorderRank.Tripod.Sharing
