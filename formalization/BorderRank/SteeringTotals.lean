import BorderRank.SteeringRoute

/-! Convert phase-indexed costs to sums over elapsed halvings. -/
noncomputable section
namespace BorderRank.Steering.Clock.Route
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {n k₀ : ℕ} (p : Route n k₀)

def during (i j : ℕ) := j < p.N ∧ i ∈ Ico (p.first j) (p.first (j+1))

def scaleAt (i : ℕ) :=
  if h : ∃ j, p.during i j then R (p.k h.choose) else n + R k₀

def delta (i : ℕ) := 1 / (p.scaleAt i : ℝ)^13

def eps (d j : ℕ) := ∑ i ∈ Ico (p.first j) (p.first (j+1)),
  Clock.err (R (p.k j)) (min (d+i) (R (p.k j)))

def loss (d j : ℕ) := ∑ i ∈ Ico (p.first j) (p.first (j+1)),
  (mesh (min (d+i) (R (p.k j))):ℝ)/(R (p.k j):ℝ)^13

theorem first_lt {j : ℕ} (hj : j < p.N) : p.first j < p.first (j+1) := by
  have u := p.sum hj.le
  have v := p.sum (j := j+1) hj
  have d := p.dec hj
  omega

theorem first_mono {j l : ℕ} (h : j ≤ l) (hl : l ≤ p.N) : p.first j ≤ p.first l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih => exact (ih (by omega)).trans (p.first_lt hl).le

theorem scale_eq {i j : ℕ} (hj : j < p.N) (hi : i ∈ Ico (p.first j) (p.first (j+1))) :
    p.scaleAt i = R (p.k j) := by
  have ex : ∃ l, p.during i l := ⟨j,hj,hi⟩
  have e := ex.choose_spec
  have l : ex.choose = j := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp e.2
    obtain ⟨hc,hd⟩ := mem_Ico.mp hi
    rcases lt_trichotomy ex.choose j with t|t|t
    · have := p.first_mono (show ex.choose+1 ≤ j from t) hj.le; omega
    · exact t
    have := p.first_mono (show j+1 ≤ ex.choose from t) e.1.le; omega
  unfold scaleAt
  rw [dite_eq_left ex,l]

theorem delta_eq {i j : ℕ} (hj : j < p.N) (hi : i ∈ Ico (p.first j) (p.first (j+1))) :
    p.delta i = 1 / (R (p.k j):ℝ)^13 := by rw [delta,p.scale_eq hj hi]

theorem scale_le (i : ℕ) : R k₀ ≤ p.scaleAt i := by
  unfold scaleAt
  split
  next e => exact Nat.pow_le_pow_right (by decide) (p.low e.choose e.choose_spec.1.le)
  omega

theorem delta_pos (i : ℕ) : 0 < p.delta i := by
  have h : 0 < p.scaleAt i := lt_of_lt_of_le (by unfold R; positivity) (p.scale_le i)
  unfold delta
  positivity

theorem length_charge (i : ℕ) : n-i ≤ 4*p.scaleAt i := by
  unfold scaleAt
  split
  next e =>
    have a := e.choose_spec.1
    have b := (mem_Ico.mp e.choose_spec.2).1
    have c := p.sum a.le
    have d := p.top _ a
    omega
  omega

theorem reindex (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ range p.N, ∑ i ∈ Ico (p.first j) (p.first (j+1)), f (R (p.k j)) i) =
    ∑ i ∈ range (p.first p.N), f (p.scaleAt i) i := by
  let g := fun j => ∑ i ∈ range (p.first j), f (p.scaleAt i) i
  have eq : ∑ j ∈ range p.N, (g (j+1)-g j) = _ := sum_range_sub g p.N
  have zero : g 0 = 0 := by simp [g,first,p.start]
  rw [zero,sub_zero] at eq
  change _ = g p.N
  rw [← eq]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  unfold g
  rw [← sum_Ico_eq_sub _ (p.first_lt h).le]
  exact sum_congr rfl fun i hi => by rw [p.scale_eq h hi]

theorem err_bounds {d : ℕ} (h₀ : 200 ≤ k₀) (hd : 10 ≤ d) :
    (∀ j < p.N, 0 ≤ p.loss d j ∧ p.loss d j ≤ p.eps d j) ∧
    (∑ j ∈ range p.N, p.eps d j) ≤ 204 ∧
    (∑ j ∈ range p.N, p.loss d j) ≤ 204/(R k₀:ℝ) := by
  have l := large h₀
  have hr (i) (_ : i < p.first p.N) :
      10 ≤ p.scaleAt i ∧ p.first p.N-i ≤ 4*p.scaleAt i := by
    have := p.scale_le i
    have := p.length_charge i
    unfold first
    omega
  refine ⟨?_,?_,?_⟩
  · intro j _
    refine ⟨sum_nonneg fun _ _ => by positivity,sum_le_sum fun i _ => ?_⟩
    unfold err
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  · unfold eps
    rw [p.reindex (fun r i => err r (min (d+i) r))]
    exact sum_loss p.scaleAt hd hr
  · unfold loss
    rw [p.reindex (fun r i => (mesh (min (d+i) r):ℝ)/(r:ℝ)^13)]
    exact round_sum p.scaleAt hd hr (by omega) (fun j _ => p.scale_le j)

end BorderRank.Steering.Clock.Route
