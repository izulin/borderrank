import BorderRank.TrackingSum

/-! The transition above the square-root width (Theorem 4.5).
The same reciprocal estimate holds for every choice under the batch cap. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Steering Tripod Tripod.Sharing Finset
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {α : ℝ}

theorem first_term (G : Geometry F) {M B r : ℕ} (p : Block α M) (hr : 1 ≤ r) :
    ratio F α M r ≤ exp 2 * (2*spacing) * M * profile α M B := by
  have h := plain_compares (p.arms le_rfl) (p.at_most_one le_rfl (by omega)) F p
    le_rfl (by omega) le_rfl (by have := p.span_pos;omega) rfl (b:=r)
  have e := plain_bounded (p.arms le_rfl) (p.at_most_one le_rfl (by omega))
    (G.point _) p.large hr (α:=α)
  apply h.trans
  have s : √M ≤ (M:ℝ) := sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast p.large) (by decide)⟩
  have := profile_nonneg α M B
  have := spacing_pos
  calc
    _ ≤ exp 2 * (2*spacing * profile α M B * M) :=
      mul_le_mul_of_nonneg_left (e.2.trans ((Region.above_one B p).trans
        ((p.step_profile B).trans (mul_le_mul_of_nonneg_left s (by positivity))))) (exp_pos _).le
    _ = _ := by ring

theorem average [Infinite F] (G : Geometry F) (ha : 1/2<α) (hb : α<1) : Average F α := by
  obtain ⟨d,hd,h⟩ := depth_exists hb
  obtain ⟨Q,hp,thin⟩ := Frame.Shape.threshold.{u} (1/2) (by norm_num) (by norm_num)
  have cp := constant_pos hb hp d
  have := spacing_pos
  refine ⟨2*constant α Q d + exp 2 * (2*spacing),by positivity,?_⟩
  have sp : Tendsto (fun M : ℕ => spread α M) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  filter_upwards [levels ha hb hd h,cheap_start (2*d) (finalCost_ge hp d),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (finalCost Q d)),
    sp.eventually (eventually_ge_atTop (d:ℝ))] with M a hc hD hK
  obtain ⟨a⟩ := a
  intro B pu r hr
  let b j := if j ∈ Ico M (2*M) then r j else 1
  have h₁ (i) : 1 ≤ b i ∧ b i ≤ B := by
    unfold b
    split
    · exact hr i ‹_›
    exact ⟨le_rfl,pu⟩
  let f j := ratio F α j (b j)
  have pf (i) : 0 ≤ f i := by unfold f ratio price cost;positivity
  have e : ∑ j ∈ Ico M (2*M), ratio F α j (r j) = ∑ j ∈ Ico M (2*M), f j :=
    sum_congr rfl (fun i hi => by simp only [f,b,ite_eq_left hi])
  rw [e]
  have pp := profile_nonneg α M B
  have step (J) (lo : M ≤ J) (hi : J ≤ 2*M) :
      ∑ j ∈ Ico J (J+a.count),f (j+1) ≤ (constant α Q d * profile α M B)*a.count := by
    let w : Region F α M d J b := ⟨a,lo,hi,fun i => (h₁ i).1,G.point _⟩
    exact w.estimate (G.li _) pu (fun i => (h₁ i).2) (hK.trans a.dim) hp (thin F) hD hc
  have c := blocks_sum (fun j => f (j+1)) (by positivity) a.cp
    (a.fewer.le.trans a.block.span_le) (fun _ => pf _) step
  have init : f M ≤ exp 2 * (2*spacing) * M * profile α M B :=
    first_term G a.block (h₁ M).1
  have u := sum_Ico_sub f (show M ≤ 2*M by omega)
  rw [sum_sub_distrib] at u
  unfold profile at init c
  linarith only [c,init,u,pf (2*M)]

theorem curves_density [Infinite F] (G : Geometry F) {C : ℝ} {E : Set ℕ}
    (ha : 1/2 < α) (hb : α < 1) (hc : 0 < C) (h : Saves F α C E) :
    Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) :=
  density_zero ha hb hc (average G ha hb) h

/-- Above the transition a single product attains the stated cost for
every sufficiently large size. An improvement by an unbounded factor,
even with a choice of batch at each size, forces density zero. -/
theorem curves [Infinite F] (G : Geometry F) (ha : 1/2 < α) (hb : α < 1) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (br (mm F N (width α N) N):ℝ) ≤ D * price α N * (log N)^(α-1/2)) ∧
    ∀ (C : ℝ) (E : Set ℕ), 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ E →
        ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 2 ^ (C * (j:ℝ)^(2-2*α)) ∧
          (br (batch r (mm F (2^j) (width α (2^j)) (2^j))):ℝ) ≤
            ε * (r * price α (2^j) * (log ((2:ℝ)^j))^(α-1/2))) →
      Tendsto (fun n : ℕ => (((range n).filter (· ∈ E)).card:ℝ) / n) atTop (𝓝 0) := by
  refine ⟨?_,fun _ _ hc h => curves_density G ha hb hc h⟩
  obtain ⟨D,p,e⟩ := above.{u} ha hb
  exact ⟨D,p,e.mono (fun _ a => a (F:=F))⟩

end BorderRank.Tracking
