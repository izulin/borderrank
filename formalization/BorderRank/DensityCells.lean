import BorderRank.DensityGrid
import BorderRank.DensityCrop

/-! # Counting marked cells and summing their volumes
The local lemma is only needed at dyadic M = 2^k. We refine to
(k+1)^4 blocks. The slight decrease in the local radius costs at
most one additional power of the logarithm in the plane. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Exceptional
open MeasureTheory Real Filter Set
open scoped Classical
variable {E I : Type} [MeasureSpace E] [MetricSpace E]

def M (k : ℕ) : ℝ := 2^k
def poly (k : ℕ) : ℝ := (k:ℝ)+1
def radius (k : ℕ) := √(M k)/(poly k)^2
def width (k : ℕ) := radius k / M k
def blocks (k : ℕ) := (k+1)^4
def block (k a j : ℕ) : Prop :=
  M k + a * (radius k)^2 ≤ (j:ℝ) ∧ (j:ℝ) < M k + (a+1:ℝ)*(radius k)^2
def threshold (k A : ℕ) (q : ℝ) := (√(M k))^(1/q) / (poly k)^A

theorem M_ge (k : ℕ) : 1 ≤ M k := one_le_pow₀ (by norm_num)
theorem M_pos (k : ℕ) : 0 < M k := zero_lt_one.trans_le (M_ge k)
theorem poly_ge (k : ℕ) : 1 ≤ poly k := by unfold poly;simp
theorem poly_pos (k : ℕ) : 0 < poly k := zero_lt_one.trans_le (poly_ge k)
theorem radius_pos (k : ℕ) : 0 < radius k :=
  div_pos (sqrt_pos.mpr (M_pos k)) (pow_pos (poly_pos k) _)

theorem width_bounds (k : ℕ) : 0 < width k ∧ width k ≤ 1 := by
  have hp := M_pos k
  have hu := M_ge k
  have hl := one_le_pow₀ (n := 2) (poly_ge k)
  refine ⟨div_pos (radius_pos k) hp, (div_le_one hp).mpr ?_⟩
  exact (div_le_self (sqrt_nonneg _) hl).trans
    (sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ hu (by decide)⟩)

theorem partition (k j : ℕ) (hj : M k ≤ j) (hj' : (j:ℝ) < 2*M k) :
    ∃ a ∈ Finset.range (blocks k), block k a j := by
  have hp := M_pos k
  have ht := poly_pos k
  have hd := radius_pos k
  let a := ⌊((j:ℝ)-M k)/(radius k)^2⌋₊
  have h₁ := div_nonneg (sub_nonneg.mpr hj) (sq_nonneg (radius k))
  have h₂ : (blocks k:ℝ)*(radius k)^2 = M k := by
    unfold blocks radius
    push_cast
    rw [div_pow,sq_sqrt hp.le]
    change (poly k)^4*(M k/((poly k)^2)^2) = M k
    field_simp
  refine ⟨a,Finset.mem_range.mpr ((Nat.floor_lt h₁).mpr
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))),?_,?_⟩
  · exact le_sub_iff_add_le'.mp ((le_div_iff₀ (by positivity)).mp (Nat.floor_le h₁))
  · exact sub_lt_iff_lt_add'.mp ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _))

theorem threshold_pow {q : ℝ} (hq : 1 ≤ q) (k A : ℕ) :
    threshold k A q ^ q ≤ √(M k) / (poly k)^A := by
  have hp := M_pos k
  have ht := poly_pos k
  have hq' := zero_lt_one.trans_le hq
  unfold threshold
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    one_div_mul_cancel hq'.ne',Real.rpow_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.self_le_rpow_of_one_le (one_le_pow₀ (poly_ge k)) hq)

theorem threshold_rev {p q : ℝ} (hp : 1 ≤ p) (h : p ≤ q) (k A : ℕ) :
    threshold k A q ≤ threshold k A p :=
  div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (M_ge k))
      (one_div_le_one_div_of_le (zero_lt_one.trans_le hp) h))
    (pow_nonneg (poly_pos k).le _)

/-- The two local counting estimates in Appendix H on a bounded
patch of directions. In the plane q is one, on the line it is
twice the larger of one and the third exponent. -/
def Count (g : Grid E I) (U : Set E) (q : E → ℝ) (cost : E → ℕ → ℝ) : Prop :=
  ∃ P : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ a < blocks k, ∀ z ∈ U, ∀ L : ℝ, 0 ≤ L →
    ∀ (S : Finset I) (x : I → E) (j : I → ℕ),
      (∀ i ∈ S, x i ∈ U ∧ dist (x i) z ≤ width k ∧
        g.code (1/M k) (x i) = i ∧ block k a (j i) ∧ cost (x i) (j i) ≤ L) →
      (S.card:ℝ) ≤ poly k ^ P * L ^ (q z) * radius k ^ (g.dim-1)

def marked (U : Set E) (q : E → ℝ) (cost : E → ℕ → ℝ) (k A a : ℕ) :=
  {x | x ∈ U ∧ ∃ j, block k a j ∧ cost x j ≤ threshold k A (q x)}

def bad (U : Set E) (q : E → ℝ) (cost : E → ℕ → ℝ) (k A : ℕ) :=
  {x | x ∈ U ∧ ∃ j : ℕ, M k ≤ j ∧ (j:ℝ) < 2*M k ∧ cost x j ≤ threshold k A (q x)}

variable {g : Grid E I} {U : Set E} {q : E → ℝ} {cost : E → ℕ → ℝ}
variable {P k A a : ℕ} {L : ℝ}

theorem marked_volume [Nonempty E] (hU : U ⊆ g.region L) (hq : ∀ z ∈ U, 1 ≤ q z)
    (cap : ∀ z ∈ U, ∀ l : ℝ, 0 ≤ l →
        ∀ (S : Finset I) (x : I → E) (j : I → ℕ),
          (∀ i ∈ S, x i ∈ U ∧ dist (x i) z ≤ width k ∧
            g.code (1/M k) (x i) = i ∧ block k a (j i) ∧ cost (x i) (j i) ≤ l) →
          (S.card:ℝ) ≤ poly k ^ P * l ^ (q z) * radius k ^ (g.dim-1))
    (i : I) :
    volume (marked U q cost k A a ∩ g.cell (width k) i) ≤
      ENNReal.ofReal (poly k ^ P * (√(M k)/poly k ^ A) * radius k ^ (g.dim-1) *
        (1/M k)^g.dim) := by
  let F := marked U q cost k A a ∩ g.cell (width k) i
  let S := (g.codes L (1/M k)).filter fun v => ∃ x ∈ F, g.code (1/M k) x = v
  have hp := M_pos k
  have ht := poly_pos k
  have hr := radius_pos k
  apply mass (g.cell (1/M k)) S _ _ (by positivity) (fun v _ => g.volume (by positivity) v)
  · intro x hx
    obtain ⟨hs,hm⟩ := g.valid (by positivity : 0 < 1/M k) x (hU hx.1.1)
    exact ⟨_,Finset.mem_filter.mpr ⟨hs,x,hx,rfl⟩,hm⟩
  · by_cases h : S.Nonempty
    · have wit (v : I) (hv : v ∈ S) : ∃ x ∈ F, g.code (1/M k) x = v :=
        (Finset.mem_filter.mp hv).2
      choose! x hx he using wit
      choose! j hj hc using fun v hv => (hx v hv).1.2
      obtain ⟨v,hv,lo⟩ := Finset.exists_min_image S (q ∘ x) h
      have hz := (hx v hv).1.1
      have hq' := hq (x v) hz
      apply le_trans (cap (x v) hz (threshold k A (q (x v))) (by unfold threshold;positivity)
        S x j (fun u hu => ⟨(hx u hu).1.1,
          g.diameter (width_bounds k).1 i _ (hx u hu).2 _ (hx v hv).2,
          he u hu,hj u hu,(hc u hu).trans (threshold_rev hq' (lo u hu) k A)⟩))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (threshold_pow hq' k A)
        (by positivity)) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero];positivity

theorem simplify_volume (g : Grid E I) (k P : ℕ) (L : ℝ) :
    (blocks k:ℝ) * (((L+1)/width k)^g.dim *
      (poly k ^ P * (√(M k)/poly k ^ (P+8)) * radius k ^ (g.dim-1) * (1/M k)^g.dim)) =
      (L+1)^g.dim / ((k:ℝ)+1)^2 := by
  have hp := M_pos k
  have ht := poly_pos k
  have hs : 0 < √(M k) := by positivity
  have he : (blocks k:ℝ) = poly k ^ 4 := by unfold blocks poly;push_cast;rfl
  rw [he,show (k:ℝ)+1 = poly k from rfl]
  rcases g.bounds with d|d <;> rw [d] <;>
    norm_num only [Nat.sub_self,pow_zero,show (2:ℕ)-1 = 1 by decide,pow_one] <;>
    unfold width radius <;> rw [pow_add] <;> field_simp

theorem present [Nonempty E] (hl : 0 ≤ L) (hU : U ⊆ g.region L)
    (hq : ∀ z ∈ U, 1 ≤ q z) (h : Count g U q cost) :
    ∃ A : ℕ, ∀ᵐ x ∂volume, x ∈ U →
      ∀ᶠ j : ℕ in atTop, threshold (Nat.log 2 j) A (q x) < cost x j := by
  obtain ⟨P,hP⟩ := h
  let A := P+8
  have vol : ∀ᶠ k : ℕ in atTop,
      volume (bad U q cost k A) ≤ ENNReal.ofReal ((L+1)^g.dim/((k:ℝ)+1)^2) := by
    filter_upwards [hP] with k hk
    have hp := M_pos k
    have ht := poly_pos k
    have hr := radius_pos k
    have hw := width_bounds k
    have hw₀ := hw.1
    rw [← simplify_volume g k P L]
    refine mass (marked U q cost k A) (Finset.range (blocks k)) ?_
      (by rw [Finset.card_range]) (by positivity) ?_
    · intro x hx
      obtain ⟨hu,j,hj,hj',hc⟩ := hx
      obtain ⟨a,ha,he⟩ := partition k j hj hj'
      exact ⟨a,ha,hu,j,he,hc⟩
    · intro a ha
      apply mass (fun i => marked U q cost k A a ∩ g.cell (width k) i)
        (g.codes L (width k)) _ (g.count hl hw.1 hw.2) (by positivity)
        (fun i _ => marked_volume hU hq (hk a (Finset.mem_range.mp ha)) i)
      intro x hx
      obtain ⟨hc,hx'⟩ := g.valid hw.1 x (hU hx.1)
      exact ⟨_,hc,hx,hx'⟩
  refine ⟨A,?_⟩
  filter_upwards [ae_rare (by positivity) vol] with x hx
  intro hu
  filter_upwards [Density.logSize_tendsto.eventually hx,eventually_ge_atTop 1] with j hj h₁
  by_contra! hn
  apply hj
  refine ⟨hu,j,?_,?_,hn⟩
  · unfold M
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : j ≠ 0)
  · unfold M
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    rw [pow_succ'] at h₂
    exact_mod_cast h₂

end BorderRank.Exceptional
