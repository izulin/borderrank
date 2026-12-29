import BorderRank.FlowFixture
import BorderRank.FlowDist

/-! The value of a state is the maximum of the clipped potentials
over all admissible subsets of the remaining deadlines. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Calendar
variable {u v : ℝ}

theorem clip_nonneg (u : ℝ) : 0 ≤ χ u := by
  unfold χ
  split
  · exact sub_nonneg.mpr (div_le_self zero_le_one ‹_›)
  exact le_rfl

theorem clip_one (u : ℝ) : χ u ≤ 1 := by
  unfold χ
  split
  · exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  exact zero_le_one

theorem clip_large (e : 0 < χ u) : 1 ≤ u := by
  by_contra b
  simp [χ,b] at e

theorem clip_compare (e : 0 < χ u) (h : χ v ≤ χ u) : v ≤ u := by
  have p := clip_large e
  by_cases q : 1 ≤ v
  · rw [χ,ite_eq_left q,χ,ite_eq_left p] at h
    exact (one_div_le_one_div (by linarith : 0 < u) (by linarith : 0 < v)).mp
      (by linarith)
  exact (le_of_not_ge q).trans p

end Calendar

namespace Board
variable (g : Board) {I : Finset ℕ}

def y (x : Position) := offset g.g.z g.α x
def t (x : Position) := depth g.g.z x
def n (x : Position) := ⌊g.t x⌋₊
def r (x : Position) := dist g.g.z (g.y x)
def a (x : Position) := skew g.g.z (g.y x)
def s (x : Position) : Scale :=
  ⟨(g.b+g.r x)^(1/6400:ℝ),by
    have p : 0 ≤ g.r x := dist_nonneg g.g _
    exact (show (10:ℝ)^40 ≤ 10^6*g.W by linarith [g.large]).trans
      (g.root.trans (rpow_le_rpow (by linarith [g.bp]) (by linarith [g.b_le]) (by norm_num)))⟩

theorem radius (x : Position) : 0 ≤ g.r x := dist_nonneg g.g _
theorem skew_bound (x : Position) : |g.a x| ≤ 10*g.r x := skew_le g.g _
theorem norm_bound (x : Position) : ‖g.y x‖^2 ≤ 4*g.r x :=
  by linarith only [show ‖g.y x‖^2/4 ≤ g.r x from dist_ge g.g _]
theorem broad (x : Position) : 10^6*g.W ≤ (g.s x).q := g.root.trans
  (rpow_le_rpow (by linarith [g.bp]) (by linarith [g.b_le,g.radius x]) (by norm_num))
theorem scale (x : Position) : g.b+g.r x = (g.s x).p 6400 := by
  change g.b+g.r x = ((g.b+g.r x)^(1/6400:ℝ))^(6400:ℤ)
  rw [← rpow_intCast,← rpow_mul (by linarith [g.bg,g.radius x])]
  norm_num

def calendar (K : ℕ) (I : Finset ℕ) (h : I ⊆ g.S) : Calendar where
  I := I
  fee := g.fee
  due := g.due
  b := g.b
  endAt := ⌈g.Λ⌉₊+1
  terms := K
  pos _ hi := (g.fee_pos (h hi)).le
  base := g.bg
  budget := (sum_le_sum_of_subset_of_nonneg h (fun _ hi _ => (g.fee_pos hi).le)).trans g.total_fee

def T (x : Position) (i : ℕ) := g.due i-g.n x

def eligible (x : Position) (I : Finset ℕ) :=
  I.Nonempty ∧ 0 ≤ g.t x ∧ ∀ i ∈ I, g.b+1 ≤ g.T x i ∧ (g.s x).p 6397 ≤ g.T x i

def candidate (K : ℕ) (u : ℝ) (x : Position) (I : Finset ℕ) :=
  if h : I ⊆ g.S ∧ g.eligible x I then
    (g.calendar K I h.1).potential g.g.z g.α g.normalization u x
  else 0

def best (K : ℕ) (u : ℝ) (x : Position) :=
  g.S.powerset.sup' (powerset_nonempty g.S) (g.candidate K u x)

theorem nonneg (K : ℕ) (u : ℝ) (x : Position) : 0 ≤ g.best K u x := by
  apply le_trans _ (le_sup' (g.candidate K u x) (mem_powerset.mpr (empty_subset g.S)))
  simp [candidate,eligible]

theorem one (K : ℕ) (u : ℝ) (x : Position) : g.best K u x ≤ 1 := by
  apply sup'_le
  intro I _
  unfold candidate
  split
  · exact Calendar.clip_one _
  exact zero_le_one

theorem below {x : Position} {K : ℕ} {u : ℝ} (h : I ⊆ g.S) (e : g.eligible x I) :
    (g.calendar K I h).potential g.g.z g.α g.normalization u x ≤ g.best K u x := by
  have p := le_sup' (g.candidate K u x) (mem_powerset.mpr h)
  rw [candidate,dite_eq_left ⟨h,e⟩] at p
  exact p

end Board

structure Live (g : Board) (K : ℕ) (u : ℝ) (x : Position) (I : Finset ℕ) : Prop where
  sub : I ⊆ g.S
  good : g.eligible x I
  pos : 0 < g.best K u x
  eq : g.best K u x = (g.calendar K I sub).potential g.g.z g.α g.normalization u x

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ}

theorem live (p : 0 < g.best K u x) : ∃ I, Live g K u x I := by
  obtain ⟨I,hi,eq⟩ := exists_mem_eq_sup' (powerset_nonempty g.S) (g.candidate K u x)
  change g.best K u x = g.candidate K u x I at eq
  unfold Board.candidate at eq
  split at eq
  next h => exact ⟨I,h.1,h.2,p,eq⟩
  next => linarith

namespace Live
variable (a : Live g K u x I) {i : ℕ}
def l := g.calendar K I a.sub

include a
theorem bp (hi : i ∈ I) : g.b+1 ≤ g.T x i := (a.good.2.2 _ hi).1
theorem low (hi : i ∈ I) : (g.s x).p 6397 ≤ g.T x i := (a.good.2.2 _ hi).2
theorem tp (hi : i ∈ I) : 0 < g.T x i := by linarith [a.bp hi,g.bg]
theorem trace : a.l.active (g.n x) := fun _ hi => (le_add_of_nonneg_right zero_le_one).trans (a.bp hi)
theorem max_time (hi : i ∈ I) : g.T x i ≤ (g.M:ℝ)^2 :=
  (sub_le_self _ (Nat.cast_nonneg _)).trans (g.max_time (a.sub hi))
theorem positive : 0 < g.normalization + g.t x - u +
      a.l.value (g.n x) (g.r x) (g.a x) := by
  have e := Calendar.clip_large (a.pos.trans_eq a.eq)
  change 1 ≤ (g.normalization + g.t x - u + a.l.value (g.n x) (g.r x) (g.a x))/10^20 at e
  linarith only [e]

theorem wins (i : ℕ) (h : (I.erase i).Nonempty) :
    (a.l.remove i).value (g.n x) (g.r x) (g.a x) ≤ a.l.value (g.n x) (g.r x) (g.a x) := by
  have p := g.below (K:=K) (u:=u) ((erase_subset i I).trans a.sub)
    ⟨h,a.good.2.1,fun _ hi => a.good.2.2 _ (mem_of_mem_erase hi)⟩
  have z := Calendar.clip_compare (a.pos.trans_eq a.eq) (p.trans_eq a.eq)
  change (g.normalization + g.t x - u + (a.l.remove i).value (g.n x) (g.r x) (g.a x))/10^20 ≤
    (g.normalization + g.t x - u + a.l.value (g.n x) (g.r x) (g.a x))/10^20 at z
  linarith only [z]
end Live
end BorderRank.Tripod.Capped.Rect.HeatFlow
