import BorderRank.SteeringMediants
/-! Farey mass lost when short denominators are removed (Lemma E.4).
A potential counts integer grid points at each denominator, using opposite
endpoint conventions on the two sides. -/
noncomputable section
namespace BorderRank.Steering.Farey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {P M : ℕ} {x y : ℝ} {t : Farey}

def grid (P d : ℕ) (x : ℝ) : ℝ :=
  2 / ((d:ℝ)*P) * ((⌈x*d⌉₊ : ℝ) + ⌊x*d⌋₊)

def potential (P M : ℕ) (x : ℝ) := ∑ d ∈ range M, grid P d x

theorem grid_mono (P d : ℕ) (h : x ≤ y) : grid P d x ≤ grid P d y := by
  have ht := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (Nat.ceil_mono ht)) (Nat.cast_le.mpr (Nat.floor_mono ht)))
    (by positivity)

theorem jump (d : ℕ) (hd : d < M) (h : x < y)
    (hj : ⌈x*d⌉₊ < ⌈y*d⌉₊ ∨ ⌊x*d⌋₊ < ⌊y*d⌋₊) :
    2 / ((d:ℝ)*P) ≤ potential P M y - potential P M x := by
  unfold potential
  rw [← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun i => grid P i y - grid P i x)
    (fun i _ => sub_nonneg.mpr (grid_mono P i h.le)) (mem_range.mpr hd))
  unfold grid
  rw [← mul_sub]
  apply le_mul_of_one_le_right (by positivity)
  have a := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) d)
  have b := Nat.ceil_mono a
  have c := Nat.floor_mono a
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (show 1 + (⌈x*d⌉₊ + ⌊x*d⌋₊) ≤ ⌈y*d⌉₊ + ⌊y*d⌋₊ by omega)

theorem grid_mass {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hp : 0 < P)
    (h : P < d + e) (u : d < M) (hm : 2*M ≤ P) :
    1 / ((d:ℝ)*e) ≤ 2 / ((d:ℝ)*P) := by
  have k : (P:ℝ) ≤ 2*e := by exact_mod_cast (show P ≤ 2*e by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) d)]

theorem Partition.loss (h : Partition P t x y) (hp : 0 < P) (hm : 2*M ≤ P) :
    t.total (fun f => if min f.d f.e < M then mass f else 0) ≤
      potential P M y - potential P M x := by
  induction h with
  | basic f d e w =>
    have hd := f.hd
    have he := f.he
    have hz : lo f < hi f := (Partition.basic f d e w).range.1
    rw [total]
    split
    next small =>
      rcases min_lt_iff.mp small with l | r
      · apply le_trans (grid_mass hd he hp w l hm)
        apply jump f.d l hz
        left
        have p := mul_lt_mul_of_pos_right hz (by positivity : (0:ℝ) < f.d)
        rw [show lo f * f.d = f.p by unfold lo; field_simp] at p ⊢
        rw [Nat.ceil_natCast]
        exact Nat.lt_ceil.mpr p
      · rw [mass,mul_comm]
        apply le_trans (grid_mass he hd hp (by omega) r hm)
        apply jump f.e r hz
        right
        have p := mul_lt_mul_of_pos_right hz (by positivity : (0:ℝ) < f.e)
        rw [show hi f * f.e = f.q by unfold hi; field_simp] at p ⊢
        rw [Nat.floor_natCast]
        exact (Nat.floor_lt (by unfold lo; positivity)).mpr p
    exact sub_nonneg.mpr (sum_le_sum fun i _ => grid_mono P i hz.le)
  | join _ _ _ il ir => rw [total]; linarith

theorem potential_bound (P M : ℕ) : potential P M 1 - potential P M 0 ≤ M * (4 / (P:ℝ)) := by
  unfold potential
  rw [← sum_sub_distrib]
  apply le_trans (b := ∑ _ ∈ range M, 4/(P:ℝ)) _ (by simp)
  apply sum_le_sum
  intro i _
  simp only [grid,one_mul,zero_mul,Nat.ceil_natCast,Nat.floor_natCast,
    Nat.ceil_zero,Nat.floor_zero,Nat.cast_zero,add_zero,mul_zero,sub_zero]
  by_cases hp : P = 0
  · simp [hp]
  by_cases hi : i = 0
  · simp [hi]; positivity
  apply le_of_eq
  field_simp
  ring

theorem shrink_tree {R : ℕ} (h : 10 ≤ R) :
    ∃ t : Farey, t.Valid ∧ t.All (fun f => R^50 ≤ f.d*f.e ∧ f.d ≤ R^50 ∧ f.e ≤ R^50) ∧
      t.count ≤ (R^50)^2 ∧ t.total mass = 1 ∧
      t.total (fun f => if min f.d f.e < R^48 then mass f else 0) ≤ 4/(R:ℝ)^2 := by
  have hr : 0 < R := by omega
  have p : 0 < R^50 := by positivity
  let f : Wedge := ⟨0,1,1,1,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨t,ht⟩ := partition (R^50) f p p
  rw [show lo f = 0 by simp [lo,f],show hi f = 1 by simp [hi,f]] at ht
  refine ⟨t,ht.valid,ht.areas,?_,by rw [ht.length,sub_zero],?_⟩
  · have c := ht.card
    rw [sub_zero,mul_one] at c
    exact_mod_cast c
  have a : 2 * R^48 ≤ R^50 := by
    rw [show 50 = 2 + 48 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  apply (ht.loss p a).trans
  apply (potential_bound _ _).trans
  apply le_of_eq
  push_cast
  field_simp

end BorderRank.Steering.Farey
