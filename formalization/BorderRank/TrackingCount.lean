import BorderRank.TrackingAverage

/-! The average reciprocal estimate gives a uniform bound on the
number of exceptional dyadic sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Finset Density
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {α C : ℝ}

theorem witness (F : Type u) [Field F] (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C)
    {M : ℕ} {u : ℝ} (hu : 0 < u) (j : ℕ) (hj : j < 2*M) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ ⌊cap α C (2*M)⌋₊ ∧
      (cheap F α C u j → 1 ≤ 2*u*scale α M * ratio F α j r) := by
  by_cases he : cheap F α C u j
  · obtain ⟨r,hr,hc',e⟩ := he
    refine ⟨r,hr,Nat.le_floor (hc'.trans (cap_mono hc hb hj.le)),fun _ => ?_⟩
    rw [ratio,← mul_div_assoc,one_le_div (cost_pos F α j hr)]
    have l := log_scale ha hb hj
    linarith only [e,mul_le_mul_of_nonneg_left l
      (show 0 ≤ u * (r * price α (2^j)) by unfold price;positivity)]
  exact ⟨1,le_rfl,Nat.le_floor (by simpa using cap_pos hc α (2*M)),fun e => (he e).elim⟩

theorem count (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) (avg : Average F α) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ M : ℕ in atTop, ∀ u : ℝ, 0 < u →
      ((Ico M (2*M)).filter (cheap F α C u)).card ≤ D*u*M := by
  obtain ⟨L,hL,h⟩ := avg
  refine ⟨2*L*(1+√(2*C)),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with M hm hp
  intro u hu
  let B := ⌊cap α C (2*M)⌋₊
  have pB : 1 ≤ B := Nat.le_floor (by simpa using cap_pos hc α (2*M))
  have bound := cap_scale hc ha hb hp
    (Nat.floor_le (zero_le_one.trans (cap_pos hc α (2*M)))) pB
  have ps : 0 < scale α M := by unfold scale;positivity
  have ex : ∀ j, ∃ r : ℕ, j < 2*M → 1 ≤ r ∧ r ≤ B ∧
      (cheap F α C u j → 1 ≤ 2*u*scale α M * ratio F α j r) := by
    intro j
    by_cases hj : j < 2*M
    · obtain ⟨r,h⟩ := witness F ha hb hc hu j hj
      exact ⟨r,fun _ => h⟩
    exact ⟨1,fun e => (hj e).elim⟩
  choose r hr using ex
  have hv := hm B pB r (fun j hj => by
    obtain ⟨p,q,_⟩ := hr j (mem_Ico.mp hj).2
    exact ⟨p,q⟩)
  have pc (i : ℕ) : 0 ≤ ratio F α i (r i) := by
    unfold ratio price cost
    positivity
  have l := (div_le_one (by positivity : 0 < 1 + scale α M)).mpr
    (by linarith : scale α M ≤ 1 + scale α M)
  have t : scale α M * (1 / (1 + scale α M) + √(log B / M)) ≤ 1 + √(2*C) := by
    rw [mul_add,mul_one_div]
    exact add_le_add l bound
  let good := (Ico M (2*M)).filter (cheap F α C u)
  change (good.card:ℝ) ≤ _
  calc
    _ = ∑ _i ∈ good, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ good, 2*u*scale α M * ratio F α i (r i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      exact (hr i (mem_Ico.mp hi').2).2.2 he
    _ ≤ ∑ i ∈ Ico M (2*M), 2*u*scale α M * ratio F α i (r i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => mul_nonneg (by positivity) (pc i))
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*u*scale α M)).trans
      linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2*u*L*M by positivity)]

theorem prefix_bound {E : ℕ → Prop} {K : ℝ} (hk : 0 ≤ K)
    {M₀ : ℕ} (hp : 1 ≤ M₀)
    (h : ∀ m : ℕ, M₀ ≤ m → ((Ico m (2*m)).filter E).card ≤ K*m) (n : ℕ) :
    (((range n).filter E).card:ℝ) ≤ 2*K*n + 2*M₀ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2*M₀
    · have t : ((range n).filter E).card ≤ 2*M₀ :=
        (card_filter_le _ _).trans ((card_range n).le.trans hn)
      exact (show (((range n).filter E).card:ℝ) ≤ 2*M₀ by exact_mod_cast t).trans
        (le_add_of_nonneg_left (by positivity))
    let m := (n+1)/2
    have h₁ : m < n := by unfold m;omega
    have h₂ : M₀ ≤ m := by unfold m;omega
    have h₃ : 3*m ≤ 2*n := by unfold m;omega
    have h₄ : n ≤ 2*m := by unfold m;omega
    have sub : ((range n).filter E) ⊆ (range m).filter E ∪ (Ico m (2*m)).filter E := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      have p := mem_range.mp hj
      by_cases e : j < m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr e,hj'⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp e,p.trans_le h₄⟩,hj'⟩)
    apply (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    have t : 3*(m:ℝ) ≤ 2*n := by exact_mod_cast h₃
    linarith only [h m h₂,ih m h₁,mul_le_mul_of_nonneg_left t hk]

end BorderRank.Tracking
