import BorderRank.FlowDiscard
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat
structure Calendar where
  I : Finset ℕ
  fee : ℕ → ℝ
  due : ℕ → ℝ
  b : ℝ
  endAt : ℕ
  terms : ℕ
  pos : ∀ i ∈ I, 0 ≤ fee i
  budget : ∑ i ∈ I, fee i ≤ 1
  base : 1 ≤ b

namespace Calendar
variable (l : Calendar) {i n j : ℕ} {t r : ℝ}
def T (t : ℝ) (i : ℕ) := l.due i - t
def F (n : ℕ) : Family where
  I := l.I.filter (fun i => l.b ≤ l.T n i)
  fee := l.fee
  T := l.T n
  pos _ hi := l.pos _ (mem_filter.mp hi).1
  time _ hi := l.base.trans (mem_filter.mp hi).2
  budget := le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i hi _ => l.pos i hi)) l.budget

theorem Fsub (n) : (l.F n).I ⊆ l.I := filter_subset _ _
theorem Ftime (hi : i ∈ (l.F n).I) : l.b ≤ l.T n i := (mem_filter.mp hi).2

def M (t r : ℝ) (j : ℕ) := ∑ i ∈ l.I, l.fee i*Heat.G (l.T t i) r*((l.T t i)⁻¹)^j
def P (n j : ℕ) (t r : ℝ) :=
  ∑ u ∈ Ico n l.endAt, (l.F u).solution l.terms j (u-t) r

def active (t : ℝ) := ∀ i ∈ l.I, l.b ≤ l.T t i
variable {l}
theorem active.tp (h : l.active t) (hi : i ∈ l.I) : 0 < l.T t i :=
  (zero_lt_one.trans_le l.base).trans_le (h i hi)

theorem active.Mp (h : l.active t) (j : ℕ) (r : ℝ) : 0 ≤ l.M t r j :=
  sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (l.pos i hi) (G_pos (h.tp hi) r).le)
    (pow_nonneg (inv_pos.mpr (h.tp hi)).le _))

theorem active.at_time (h : l.active n) (j r) : (l.F n).M j r = l.M n r j := by
  have e : (l.F n).I = l.I := filter_eq_self.mpr h
  unfold Family.M M
  rw [e]
  refine sum_congr rfl fun i hi => ?_
  rw [Family.mass,Family.xeq _ (show i ∈ (l.F n).I from e.symm ▸ hi)]
  change l.fee i * (l.T n i)⁻¹ * exp (-(l.T n i)⁻¹*r) * _ = _
  unfold Heat.G
  rw [show -(l.T n i)⁻¹*r = -r/l.T n i by ring]
  change l.fee i * (l.T n i)⁻¹ * exp _ * ((l.T n i)⁻¹)^j = _
  ring

theorem count (h : l.active t) (beginTime : t ≤ n) (hi : i ∈ l.I) :
    (((Ico n l.endAt).filter (fun u => i ∈ (l.F u).I)).card:ℝ) ≤ l.T t i := by
  let S := (Ico n l.endAt).filter (fun u => i ∈ (l.F u).I)
  have v : S ⊆ Ico n (n+⌊l.T t i⌋₊) := by
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have g := (mem_Ico.mp a).1
    have e : ((u-n+1:ℕ):ℝ) ≤ l.T t i := by
      rw [Nat.cast_add,Nat.cast_sub g,Nat.cast_one]
      have p := l.Ftime b
      unfold T at *
      linarith [l.base]
    have d := Nat.le_floor e
    exact mem_Ico.mpr ⟨g,by omega⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card v))
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  exact Nat.floor_le (h.tp hi).le

theorem calendar_sum (h : l.active t) (j : ℕ) (_hr : 0 ≤ r) (beginTime : t ≤ n) :
    (∑ u ∈ Ico n l.endAt, ∑ i ∈ (l.F u).I,
      l.fee i * Heat.G (l.T t i) r*((l.T t i)⁻¹)^(2+j)) ≤ l.M t r (j+1) := by
  let a := fun i => l.fee i * Heat.G (l.T t i) r*((l.T t i)⁻¹)^(2+j)
  have e (u : ℕ) : ∑ i ∈ (l.F u).I, a i =
      ∑ i ∈ l.I, if i ∈ (l.F u).I then a i else 0 := by
    rw [← sum_filter,show l.I.filter (fun i => i ∈ (l.F u).I) = (l.F u).I from
      by ext i;rw [mem_filter,and_iff_right_of_imp (fun hi => l.Fsub u hi)]]
  change (∑ u ∈ Ico n l.endAt, ∑ i ∈ (l.F u).I, a i) ≤ _
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have y := h.tp hi
  have p := G_pos y r
  have b := l.pos i hi
  refine (mul_le_mul_of_nonneg_right (count h beginTime hi) (show 0 ≤ a i from
      by unfold a;positivity)).trans_eq ?_
  unfold a
  rw [show 2+j=j+1+1 by omega,pow_succ]
  field_simp

theorem Pbound (h : l.active t) (j : ℕ) (hr : 0 ≤ r) (beginTime : t ≤ n) :
    |l.P n j t r| ≤ Family.fac j * l.M t r (j+1) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (calendar_sum h j hr beginTime)
    (Family.fac_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  have p := sub_nonneg.mpr (beginTime.trans (Nat.cast_le.mpr (mem_Ico.mp hu).1))
  refine ((l.F u).bound l.terms j p hr).trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show (l.F u).T i+(u-t) = l.T t i from show l.due i-u+(u-t) = l.due i-t by ring]
  rfl

end Calendar
end BorderRank.Tripod.Capped.Rect.HeatFlow
