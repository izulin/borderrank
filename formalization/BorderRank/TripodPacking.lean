import BorderRank.TripodWeighted
import BorderRank.TripodDyadic
import BorderRank.TripodPrefix

/-! Appendix C, Lemma C.1. A spectral bound for simultaneous
conversions at arbitrarily different batch sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Finset Real
universe u
variable {K : Type u} [Field K] {h : Arms} {n : ℕ}

/-- Simultaneous conversions on nested copy counts. -/
theorem nested [Infinite K] (s : Contact K h) (W : Tensor K) (T : Fin n → Tensor K)
    (R : ℕ) (b l : Fin n → ℕ)
    (pl : ∀ i, 0 < l i) (eq : ∀ i, R = b i * l i) (dv : ∀ i j, l i ≤ l j → l i ∣ l j)
    (q X Y Z : Fin n → ℝ) (Q : ℝ)
    (target : ∀ i, batch (b i) W ⊵ T i) (pay : ∀ i, q i ≤ s.f (T i)) (pq : ∀ i, 0 < q i)
    (x : ∀ i, (Fintype.card (T i).shape.X : ℝ)^h.X ≤ X i)
    (y : ∀ i, (Fintype.card (T i).shape.Y : ℝ)^h.Y ≤ Y i)
    (z : ∀ i, (Fintype.card (T i).shape.Z : ℝ)^h.Z ≤ Z i)
    (bound : ∀ i, X i*Y i*Z i ≤ Q*q i)
    (sy : Weighted Q h.Y q Y) (sz : Weighted Q h.Z q Z) :
    ∑ i, (l i : ℝ)*q i ≤ 2*(R*s.f W) := by
  rw [← s.copies]
  have pl' (i) : 0 < (l i : ℝ) := by exact_mod_cast pl i
  refine packing s.toSpectrum (batch R W) (fun i => multi (l i) (T i).shape)
    (fun i => l i * q i) (fun i => mul_nonneg (pl' i).le (pq i).le) ?_
  intro δ d
  choose f hf using fun i => s.approx (target i)
    ((sub_lt_self (q i) (div_pos d (pl' i))).trans_le (pay i))
  refine ⟨fun i => repeatMap W (eq i) (f i),fun i => ?_,fun i j k e => ?_⟩
  · rw [diagonal,s.copies]
    have a := mul_lt_mul_of_pos_left (hf i) (pl' i)
    rw [mul_sub,mul_div_cancel₀ _ (pl' i).ne'] at a
    exact a
  obtain ⟨px,py,pz,hq⟩ := dimensions s T q X Y Z Q pay pq x y z bound i
  obtain ⟨a,pa,di,dj,dk,ha⟩ := common_prefix pl dv i j k
  have pa' : 0 < (a:ℝ) := by exact_mod_cast pa
  have ha' : (a:ℝ)=l i ∨ (a:ℝ)=l j ∨ (a:ℝ)=l k := by exact_mod_cast ha
  have cost := prefix_bound s _ di dj dk pa (support W (eq i) (eq j) (eq k)
    (f i) (f j) (f k) di dj dk) (x i) (y j) (z k)
  exact cost.trans (charge px py pz pq hq bound sy sz e (pl' i) (pl' j) (pl' k) pa' ha')

/-- Lemma C.1. Positivity of the copy counts, the source price and
the slack factor follow from the stated conditions for a nonempty list. -/
theorem share [Infinite K] (s : Contact K h) (W : Tensor K) (T : Fin n → Tensor K)
    (r : Fin n → ℕ) (q X Y Z : Fin n → ℝ) (Q : ℝ)
    (target : ∀ i, batch (r i) W ⊵ T i) (pay : ∀ i, q i ≤ s.f (T i)) (pq : ∀ i, 0 < q i)
    (x : ∀ i, (Fintype.card (T i).shape.X : ℝ)^h.X ≤ X i)
    (y : ∀ i, (Fintype.card (T i).shape.Y : ℝ)^h.Y ≤ Y i)
    (z : ∀ i, (Fintype.card (T i).shape.Z : ℝ)^h.Z ≤ Z i)
    (bound : ∀ i, X i*Y i*Z i ≤ Q*q i)
    (sy : Weighted Q h.Y q Y) (sz : Weighted Q h.Z q Z) :
    ∑ i, q i/(r i*s.f W) ≤ 4 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl hempty => simp
  | inr idx =>
    have cost (i) : 0 < (r i : ℝ)*s.f W := by
      rw [← s.copies]
      exact (pq i).trans_le ((pay i).trans (s.mono (target i)))
    have pr (i) : 0 < r i := by
      exact_mod_cast pos_of_mul_pos_left (cost i) (s.nonneg W)
    have pf := pos_of_mul_pos_right (cost idx.some) (Nat.cast_nonneg _)
    obtain ⟨R,b,l,pR,le,lt,pl,eq,dv⟩ := common_batch r pr
    refine unpad pr pq pf pR lt eq (nested s W T R b l pl eq dv q X Y Z Q ?_ pay pq x y z bound sy sz)
    exact fun i => ((unitTensor.mono K (le i)).right W).trans (target i)

end BorderRank.Tripod.Sharing
