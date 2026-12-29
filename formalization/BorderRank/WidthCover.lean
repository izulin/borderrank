import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import BorderRank.Tripod

/-! Passing from finite sets of separated widths to the measure statement of
Appendix G. Only outer measure is used. -/
noncomputable section
namespace BorderRank.Width
open MeasureTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {U : Set ℝ} {a b r : ℝ}

theorem finite (h : U ⊆ Icc a b) : volume U ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_Icc]; finiteness) (measure_mono h)

theorem inhabited (h : 0 < volume.real U) : U.Nonempty := by
  by_contra! e
  rw [e] at h
  simp at h

theorem separated (n : ℕ) (hr : 0 < r)
    (h : U ⊆ Icc a b) (size : 2*n*r < volume.real U) :
    ∃ β : Fin (n+1) → ℝ, (∀ i, β i ∈ U) ∧
      ∀ i j, i.val = j.val+1 → r ≤ β i - β j := by
  induction n generalizing U with
  | zero =>
    obtain ⟨γ,hγ⟩ := inhabited (lt_of_le_of_lt (by positivity) size)
    exact ⟨fun _ => γ,fun _ => hγ,by intros;omega⟩
  | succ n ih =>
    have p := inhabited (lt_of_le_of_lt (by positivity) size)
    obtain ⟨γ,hγ,hlo⟩ := exists_lt_of_csInf_lt p (lt_add_of_pos_right (sInf U) hr)
    let V := U ∩ Ici (γ+r)
    have v : V ⊆ Icc a b := fun _ x => h x.1
    have c : U ⊆ Icc (sInf U) (sInf U+2*r) ∪ V := by
      intro x hx
      rcases le_total (γ+r) x with l|l
      · exact .inr ⟨hx,l⟩
      exact .inl ⟨csInf_le ⟨a,fun _ z => (h z).1⟩ hx,by linarith⟩
    have z : volume.real U ≤ 2*r + volume.real V := by
      have hv := finite v
      have hu := (measureReal_mono (μ := volume) c (by have := finite (Subset.rfl : Icc (sInf U) (sInf U+2*r) ⊆ Icc (sInf U) (sInf U+2*r)); finiteness)).trans
        (measureReal_union_le _ _)
      rw [volume_real_Icc,add_sub_cancel_left,max_eq_left (by positivity)] at hu
      exact hu
    obtain ⟨β,mem,gap⟩ := ih v (by push_cast at size;linarith)
    refine ⟨Fin.cons γ β,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hγ
      | succ j => exact (mem j).1
    intro i j d
    cases i using Fin.cases with
    | zero => simp at d
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ,Fin.cons_zero]
        have e : γ+r ≤ β i := (mem i).2
        linarith
      | succ j =>
        simp only [Fin.cons_succ]
        exact gap i j (by simpa using d)

/-- Each interval of length 1/t contains at most P separated witnesses. -/
def Local (U : Set ℝ) (r t P : ℝ) : Prop :=
  ∀ {n : ℕ} (β : Fin n → ℝ), (∀ i, β i ∈ U) →
    (∀ i j, |β i-β j| ≤ 1/t) →
    (∀ i j, i.val = j.val+1 → r ≤ β i-β j) → (n:ℝ) ≤ P

theorem local_bound {t P : ℝ} (hr : 0 < r) (hp : 0 ≤ P)
    (cap : Local U r t P) (a : ℝ) :
    volume.real (U ∩ Icc a (a+1/t)) ≤ 2*P*r := by
  by_contra! e
  obtain ⟨β,m,g⟩ := separated ⌊P⌋₊ hr (inter_subset_right (s := U)
    (t := Icc a (a+1/t))) (lt_of_le_of_lt (by gcongr;exact Nat.floor_le hp) e)
  have u := cap β (fun i => (m i).1) (fun i j => by
    obtain ⟨x,y⟩ := (m i).2
    obtain ⟨z,w⟩ := (m j).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩) g
  push_cast at u
  linarith [Nat.lt_floor_add_one P]

theorem cover {M t P : ℝ} (hm : 0 ≤ M) (hr : 0 < r) (ht : 1 ≤ t)
    (hp : 0 ≤ P) (h : U ⊆ Icc 0 M) (cap : Local U r t P) :
    volume.real U ≤ ((M+1)*t)*(2*P*r) := by
  have pt : 0 < t := by linarith
  let g (i : ℕ) := U ∩ Icc ((i:ℝ)/t) (i/t+1/t)
  let n := ⌊M*t⌋₊+1
  have e : U = ⋃ i ∈ Finset.range n, g i := by
    apply Subset.antisymm
    · intro x hx
      have y := h hx
      refine mem_iUnion.mpr ⟨⌊x*t⌋₊,mem_iUnion.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right y.2 pt.le))),hx,?_,?_⟩⟩
      · exact (div_le_iff₀ pt).mpr (Nat.floor_le (mul_nonneg y.1 pt.le))
      · rw [← add_div,le_div_iff₀ pt];exact (Nat.lt_floor_add_one _).le
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨_,mem⟩ := mem_iUnion.mp hi
      exact mem.1
  rw [e]
  apply (measureReal_biUnion_finset_le _ g).trans
  apply le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) =>
    local_bound hr hp cap ((i:ℝ)/t)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold n
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ M*t)]

/-- Extract one bound on the implied constant, the start size, and the
distance from the two ends of the parameter range. -/
theorem uniform_subset {p : ℝ → ℕ → Prop} (hu : volume U ≠ 0)
    (h : ∀ β ∈ U, 1/2 < β ∧ ∃ m : ℕ, ∀ l : ℕ, m ≤ l → p β l) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ V : Set ℝ, 0 < volume.real V ∧
      V ⊆ Icc (1/2+1/(m:ℝ)) m ∧ ∀ β ∈ V, p β m := by
  let S (m : ℕ) := {β : ℝ | 2 ≤ m ∧ β ∈ Icc (1/2+1/(m:ℝ)) m ∧ p β m}
  have sub : U ⊆ ⋃ m, S m := by
    intro β hβ
    obtain ⟨l,m,e⟩ := h β hβ
    let n := max 2 (max m (max ⌈β⌉₊ ⌈1/(β-1/2)⌉₊))
    have hn : 2 ≤ n := le_max_left _ _
    have po : 0 < (n:ℝ) := by positivity
    have q : 1/(β-1/2) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold n;omega))
    have v : 1/(n:ℝ) ≤ β-1/2 := by
      rw [div_le_iff₀ po,mul_comm];exact (div_le_iff₀ (by linarith)).mp q
    exact mem_iUnion.mpr ⟨n,hn,⟨by linarith,(Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by unfold n;omega))⟩,e n (by unfold n;omega)⟩
  have ne : ∃ n, volume (S n) ≠ 0 := by
    by_contra! hno
    exact hu (measure_mono_null sub (measure_iUnion_null_iff.mpr hno))
  obtain ⟨m,x⟩ := ne
  have z : S m ⊆ Icc (1/2+1/(m:ℝ)) m := fun _ v => v.2.1
  have y := lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff (finite z)).mp x))
  obtain ⟨β,hβ⟩ := inhabited y
  exact ⟨m,hβ.1,S m,y,z,fun _ v => v.2.2⟩

end BorderRank.Width
