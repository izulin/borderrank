import BorderRank.TrackingCount
import BorderRank.ThinThreshold

/-! Theorem 4.5, with the density conclusion reduced to the finite
reciprocal estimate. The single-product estimates use the explicit
thin-matrix construction from the companion formalization. -/
noncomputable section
set_option autoImplicit false
namespace BorderRank.Tracking
open Real Filter Finset
open scoped Classical Topology
universe u

theorem quadratic {α : ℝ} (ha : α ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {F : Type u} [Field F] [Infinite F],
      (N:ℝ)^2 ≤ br (mm F N (width α N) N) ∧
      (br (mm F N (width α N) N):ℝ) ≤ C * (N:ℝ)^2 :=
  bounded Steering.Frame.Shape.threshold ha

theorem above {α : ℝ} (ha : 1/2 < α) (hb : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {F : Type u} [Field F] [Infinite F],
      (br (mm F N (width α N) N):ℝ) ≤ C * price α N * (log N)^(α-1/2) :=
  growing Steering.Frame.Shape.threshold ha hb

/-- Little-o along an exceptional set. The positive batch size can be
chosen separately for each j and for each desired precision. -/
def Saves (F : Type u) [Field F] (α C : ℝ) (E : Set ℕ) :=
  ∀ u : ℝ, 0 < u → ∀ᶠ j : ℕ in atTop, j ∈ E → cheap F α C u j

theorem density_zero {F : Type u} [Field F] {α C : ℝ} {E : Set ℕ}
    (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) (avg : Average F α)
    (h : Saves F α C E) :
    Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨D,pd,e⟩ := count ha hb hc avg
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun n =>
    ha.trans_le (by positivity)),?_⟩
  intro ε he
  let u := ε / (4*D)
  have pu : 0 < u := by unfold u;positivity
  obtain ⟨M,pM⟩ := eventually_atTop.mp (e.and ((h u pu).and (eventually_ge_atTop 1)))
  have bp : ∀ m : ℕ, M ≤ m → ((Ico m (2*m)).filter (· ∈ E)).card ≤ D*u*m := by
    intro m hm
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans ((pM m hm).1 u pu)
    intro j hj
    obtain ⟨hp,hj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hp,(pM j (hm.trans (mem_Ico.mp hp).1)).2.1 hj⟩
  have t : Tendsto (fun n : ℕ => 2*(M:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (gt_mem_nhds (half_pos he)),eventually_ge_atTop 1] with n hε hn
  have pn : 0 < (n:ℝ) := by positivity
  rw [div_lt_iff₀ pn] at hε ⊢
  have eq : 2*(D*u) = ε/2 := by unfold u;field_simp;norm_num
  have b := prefix_bound (E := fun j => j ∈ E) (mul_pos pd pu).le (pM M le_rfl).2.2 bp n
  rw [eq] at b
  linarith

end BorderRank.Tracking
