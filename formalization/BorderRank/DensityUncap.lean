import BorderRank.Density

/-!
# Removing the batch cap in Appendix C

A finite matching proof replaces integration over all level sets. Choose
one index of the translated interval [j + k, j + 2k] for each j, with at
most two assignments to any index. This simultaneously transfers the total
weighted reciprocal cost at all thresholds.
-/

namespace BorderRank.Density
open Finset
open scoped Classical
noncomputable section

/-- Process the indices in decreasing order. When j is processed, only
indices j+1,...,j+2k could already have used any of its k+1 positions. -/
theorem two_to_one_shift (s : Finset ℕ) (k : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, (∀ i ∈ s, i + k i ≤ f i ∧ f i ≤ i + 2 * k i) ∧
      ∀ n : ℕ, (s.filter fun i => f i = n).card ≤ 2 := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨id, by simp⟩
  | insert j s hs ih =>
    obtain ⟨f,hf,hcnt⟩ := ih
    let W := Icc (j + k j) (j + 2*k j)
    have hsub : (s.filter fun i => f i ∈ W) ⊆ Icc (j+1) (j + 2*k j) := by
      intro i hi
      obtain ⟨hi,hfi⟩ := mem_filter.mp hi
      obtain ⟨_,hfi⟩ := mem_Icc.mp hfi
      exact mem_Icc.mpr ⟨hs i hi, le_trans (Nat.le_add_right i (k i))
        ((hf i hi).1.trans hfi)⟩
    have hp : ∃ n ∈ W, (s.filter fun i => f i = n).card ≤ 1 := by
      by_contra! h
      have hh : ∑ _n ∈ W, 2 ≤ ∑ n ∈ W, (s.filter fun i => f i = n).card :=
        sum_le_sum h
      rw [sum_const, smul_eq_mul, sum_card_fiberwise_eq_card_filter] at hh
      have hbad := hh.trans (card_le_card hsub)
      unfold W at hbad
      rw [Nat.card_Icc, Nat.card_Icc] at hbad
      omega
    obtain ⟨n,hn,hsmall⟩ := hp
    let g : ℕ → ℕ := fun i => if i = j then n else f i
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [g] using mem_Icc.mp hn
      · simpa [g,(hs i hi).ne'] using hf i hi
    · intro q
      have heq : (s.filter fun i => g i = q) = (s.filter fun i => f i = q) := by
        apply filter_congr
        intro i hi
        simp [g,(hs i hi).ne']
      rw [filter_insert, heq, show g j = n by simp [g]]
      by_cases hq : n = q
      · subst q
        rw [ite_eq_left rfl]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ hsmall)
      · rw [ite_eq_right hq]
        exact hcnt q

/-- Weighted version of the finite matching lemma. Both zero and positive
shifts are allowed. The assumption on the target interval only concerns
actual translates of the indices being summed. -/
theorem shift_sum_le {s t : Finset ℕ} (k : ℕ → ℕ) {c : ℝ} (hc : 0 ≤ c)
    {E F : ℕ → ℝ} (hF : ∀ n ∈ t, 0 ≤ F n)
    (h : ∀ j ∈ s, ∀ n ∈ Icc (j + k j) (j + 2*k j), n ∈ t ∧ E j ≤ c * F n) :
    ∑ j ∈ s, E j ≤ 2 * c * ∑ n ∈ t, F n := by
  obtain ⟨f,hf,hcnt⟩ := two_to_one_shift s k
  have hv (j : ℕ) (hj : j ∈ s) := h j hj (f j) (mem_Icc.mpr (hf j hj))
  rw [← sum_fiberwise_of_maps_to (fun j hj => (hv j hj).1) E, mul_sum]
  refine sum_le_sum fun n hn => ?_
  calc
    _ ≤ ∑ _j ∈ s.filter (fun j => f j = n), c * F n := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,heq⟩ := mem_filter.mp hj
      simpa [heq] using (hv j hj).2
    _ = ((s.filter (fun j => f j = n)).card:ℝ) * (c * F n) := by simp
    _ ≤ 2 * (c * F n) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcnt n) (mul_nonneg hc (hF n hn))
    _ = _ := by ring

/-- If one batch at j can be shifted to *every* position of its assigned
interval, its contribution can be charged to one position. Batches with
a shift exceeding M are bounded at the original size. -/
theorem uncap_sum {J M : ℕ} {a c : ℝ} {E F : ℕ → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hF : ∀ n ∈ Ico J (J + 3*M), 0 ≤ F n)
    (h : ∀ j ∈ Ico J (J+M), E j ≤ a ∨
      ∃ k ≤ M, ∀ n ∈ Icc (j + k) (j + 2*k), E j ≤ c * F n) :
    ∑ j ∈ Ico J (J+M), E j ≤ M * a + 2 * c * ∑ n ∈ Ico J (J+3*M), F n := by
  let s := Ico J (J+M)
  let p (j : ℕ) := E j ≤ a
  have hk : ∀ j ∈ s.filter (fun j => ¬ p j), ∃ k ≤ M,
      ∀ n ∈ Icc (j + k) (j + 2*k), E j ≤ c * F n := by
    intro j hj
    obtain ⟨hj,hjp⟩ := mem_filter.mp hj
    exact (h j hj).resolve_left hjp
  choose! k hk₁ hk₂ using hk
  rw [← sum_filter_add_sum_filter_not s p]
  apply add_le_add
  · calc
      _ ≤ ∑ _j ∈ s.filter p, a := sum_le_sum (fun _ hj => (mem_filter.mp hj).2)
      _ = ((s.filter p).card:ℝ) * a := by simp
      _ ≤ (M:ℝ) * a := by
        apply mul_le_mul_of_nonneg_right _ ha
        have hcard := card_le_card (filter_subset p s)
        simpa [s,Nat.card_Ico] using (Nat.cast_le (α := ℝ)).mpr hcard
  · apply shift_sum_le k hc hF
    intro j hj n hn
    refine ⟨?_,hk₂ j hj n hn⟩
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hj).1
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hn
    have h₅ := hk₁ j hj
    exact mem_Ico.mpr (by omega)

/-- Time-dependent part of the bound on a ray in Appendix C.
The parameter b is the squared price excess and d is the penalty
for a nontrivial auxiliary tensor. -/
def ray (b d : ℝ) (M : ℕ) : ℝ := d^2 / b * Real.log (1 + b*M/d^2)

theorem ray_triple {b d : ℝ} (hb : 0 < b) (hd : 1 ≤ d) (M : ℕ) :
    ray b d (3*M) ≤ 3 * ray b d M := by
  have hd' : 0 < d := by linarith
  have hu : 0 ≤ b*M/d^2 := by positivity
  have hl : Real.log (1+3*(b*M/d^2)) ≤ 3 * Real.log (1+b*M/d^2) := by
    calc
      _ ≤ Real.log ((1+b*M/d^2)^3) := by
        apply Real.log_le_log (by positivity)
        nlinarith [pow_nonneg hu 3, sq_nonneg (b*M/d^2)]
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold ray
  rw [Nat.cast_mul, Nat.cast_ofNat, show b*(3*M)/d^2 = 3*(b*M/d^2) by ring, mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem ray_tail {b d : ℝ} (hb : 0 < b) (hd : 1 ≤ d) (M : ℕ) :
    (M:ℝ) / (1 + b*M) ≤ ray b d M := by
  have hd' : 0 < d := by linarith
  have hv : 0 < 1 + b*M/d^2 := by positivity
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at hx
  calc
    _ ≤ (M:ℝ) / (1 + b*M/d^2) := by
      apply div_le_div_of_nonneg_left (by positivity) hv
      have h₁ : 1 ≤ d^2 := by nlinarith
      exact add_le_add_right (div_le_self (by positivity) h₁) _
    _ = d^2 / b * (1 - (1 + b*M/d^2)⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Removal of the cap in the reciprocal moment on every interval,
with the loss bounded by an explicit multiple of the capped constant. -/
theorem uncap_ray {J M : ℕ} {b d A C η : ℝ} {E F : ℕ → ℝ}
    (hb : 0 < b) (hd : 1 ≤ d) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 1 ≤ η)
    (hF : ∀ n ∈ Ico J (J + 3*M), 0 ≤ F n)
    (hcap : ∑ n ∈ Ico J (J+3*M), F n ≤ C * η^2 * ray b d (3*M))
    (h : ∀ j ∈ Ico J (J+M), E j ≤ A / (1 + b*M) ∨
      ∃ k ≤ M, ∀ n ∈ Icc (j + k) (j + 2*k), E j ≤ A * F n) :
    ∑ j ∈ Ico J (J+M), E j ≤ A * (1 + 6*C) * η^2 * ray b d M := by
  have hp : 1 ≤ η^2 := by nlinarith
  have hn := ray_tail hb hd M
  have h₁ : (M:ℝ) * (A / (1 + b*M)) ≤ A * η^2 * ray b d M := by
    calc
      _ = A * ((M:ℝ) / (1 + b*M)) := by ring
      _ ≤ A * η^2 * ray b d M := mul_le_mul
        (le_mul_of_one_le_right hA hp) hn (by positivity) (by positivity)
  have h₂ := hcap.trans (mul_le_mul_of_nonneg_left (ray_triple hb hd M) (by positivity))
  refine (uncap_sum (by positivity) hA hF h).trans ?_
  convert add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*A by positivity)) using 1
  ring

/-- Penalty for batches larger than a prescribed cap, in natural logarithms. -/
def excess (r a : ℕ) : ℝ := max 0 (Real.log ((r:ℝ)/a))

def offset (w : ℝ) (r a : ℕ) : ℕ := 1 + ⌈excess r a / w⌉₊

def reciprocal (b : ℝ) (a : ℕ) (H : ℕ → ℕ → ℝ) (j r : ℕ) : ℝ :=
  1 / ((1 + b * excess r a) * H j r ^ 2)

/-- Natural-log overhead conversion inequality needed when a batch is
substituted in the next k sizes. G is the best overhead under the cap. -/
def BatchShift (w b K : ℝ) (a : ℕ) (G : ℕ → ℝ) (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ j r : ℕ, 1 ≤ j → 1 ≤ r →
    ∀ i ∈ Icc (offset w r a) (2 * offset w r a),
      G (j+i) ≤ K * Real.sqrt (1 + b * excess r a) * H j r

/-- The ceiling is the only source of a constant in the long-shift estimate. -/
theorem large_offset {w b : ℝ} {M a r : ℕ}
    (hw : 0 < w) (hb : 0 < b) (hk : M < offset w r a) :
    1 + b * M ≤ (1 + b + w⁻¹) * (1 + b * excess r a) := by
  have he : 0 ≤ excess r a := le_max_left _ _
  have hM : M ≤ ⌈excess r a / w⌉₊ := by unfold offset at hk; omega
  have hM' := (Nat.cast_le (α := ℝ)).mpr hM
  have hml := hM'.trans (Nat.ceil_lt_add_one (div_nonneg he hw.le)).le
  have hi : 0 ≤ w⁻¹ := by positivity
  rw [div_eq_mul_inv] at hml
  nlinarith only [hi, mul_nonneg (show 0 ≤ 1 + b by positivity) (mul_nonneg hb.le he),
    mul_le_mul_of_nonneg_left hml hb.le]

/-- Reciprocal estimate for every choice of an independent batch at
each size. The constant is uniform in the choices and in the cap. -/
theorem uncap_choices {J M a : ℕ} {w b d K C η : ℝ} {G : ℕ → ℝ} {H : ℕ → ℕ → ℝ}
    (hJ : 1 ≤ J) (hw : 0 < w) (hb : 0 < b) (hd : 1 ≤ d) (hC : 0 ≤ C) (hη : 1 ≤ η)
    (hg : ∀ j : ℕ, 1 ≤ j → 0 < G j) (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hcap : ∑ n ∈ Ico J (J+3*M), 1 / G n ^ 2 ≤ C * η^2 * ray b d (3*M))
    (hshift : BatchShift w b K a G H)
    (r : ℕ → ℕ) (hr : ∀ j : ℕ, 1 ≤ j → 1 ≤ r j) :
    ∑ j ∈ Ico J (J+M), reciprocal b a H j (r j) ≤
      (1 + b + w⁻¹ + K^2) * (1 + 6*C) * η^2 * ray b d M := by
  apply uncap_ray hb hd (by positivity) hC hη (fun _ _ => by positivity) hcap
  intro j hj
  have hj' := hJ.trans (mem_Ico.mp hj).1
  have h₁ := hh j (r j) hj' (hr j hj')
  have hp : 0 < H j (r j) := lt_of_lt_of_le zero_lt_one h₁
  have he : 0 ≤ excess (r j) a := le_max_left _ _
  by_cases hle : offset w (r j) a ≤ M
  · right
    refine ⟨_,hle,fun n hn => ?_⟩
    obtain ⟨hjl,hju⟩ := mem_Icc.mp hn
    have hg' := hg n (by omega)
    have hgn := hshift j (r j) hj' (hr j hj') (n-j) (mem_Icc.mpr (by omega))
    rw [show j+(n-j) = n by omega] at hgn
    have hs := pow_le_pow_left₀ hg'.le hgn 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
    unfold reciprocal
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · left
    have hgn := large_offset hw hb (lt_of_not_ge hle)
    unfold reciprocal
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine hgn.trans ?_
    apply mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) _ (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)

/-- Maximum exists for b>0. Beyond the first price cutoff all terms
are at most the value realized by r=1. -/
theorem reciprocal_max {a j : ℕ} {H : ℕ → ℕ → ℝ} {b : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ H j r) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ r : ℕ, 1 ≤ r → reciprocal b a H j r ≤ reciprocal b a H j q := by
  let L := (1 + b * excess 1 a) * H j 1 ^ 2 / b
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  let T := ⌈(a:ℝ) * Real.exp L⌉₊ + 1
  have ht : 1 ∈ Icc 1 T := mem_Icc.mpr ⟨le_rfl, Nat.le_add_left _ _⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image (Icc 1 T) (reciprocal b a H j) ⟨1,ht⟩
  refine ⟨q, (mem_Icc.mp hq).1, ?_⟩
  intro r hr
  by_cases hle : r ≤ T
  · exact hmax r (mem_Icc.mpr ⟨hr, hle⟩)
  refine le_trans ?_ (hmax 1 ht)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hm : (a:ℝ) * Real.exp L ≤ r :=
    (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr (by unfold T at hle; omega))
  have hlog : L ≤ excess r a := by
    apply le_max_of_le_right
    rw [← Real.exp_le_exp, Real.exp_log (by positivity), le_div_iff₀ ha', mul_comm]
    exact hm
  have he : 0 ≤ excess 1 a := le_max_left _ _
  have he' : 0 ≤ excess r a := le_max_left _ _
  have h1p : 0 < H j 1 := lt_of_lt_of_le zero_lt_one (hh 1 le_rfl)
  unfold reciprocal
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ 1 + b * excess r a by positivity)
    (show 1 ≤ H j r ^ 2 by nlinarith [hh r hr]))
  unfold L at hlog
  rw [div_le_iff₀ hb] at hlog
  linarith

/-- The conclusion of the uncapping argument, with actual maxima over
all positive batch sizes and a bound on every interval. -/
theorem uncap_all {a : ℕ} {w b d K C η : ℝ} {G : ℕ → ℝ} {H : ℕ → ℕ → ℝ}
    (ha : 1 ≤ a) (hw : 0 < w) (hb : 0 < b) (hd : 1 ≤ d) (hC : 0 ≤ C) (hη : 1 ≤ η)
    (hg : ∀ j : ℕ, 1 ≤ j → 0 < G j) (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hcap : ∀ J M : ℕ, 1 ≤ J →
      ∑ n ∈ Ico J (J+M), 1 / G n ^ 2 ≤ C * η^2 * ray b d M)
    (hshift : BatchShift w b K a G H) :
    ∃ E : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → IsGreatest {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal b a H j r} (E j)) ∧
      ∀ J M : ℕ, 1 ≤ J →
        ∑ j ∈ Ico J (J+M), E j ≤
          (1 + b + w⁻¹ + K^2) * (1 + 6*C) * η^2 * ray b d M := by
  choose! q hq hmax using fun (j : ℕ) (hj : 1 ≤ j) =>
    reciprocal_max (j := j) ha hb (fun r hr => hh j r hj hr)
  refine ⟨fun j => reciprocal b a H j (q j), ?_, ?_⟩
  · intro j hj
    refine ⟨⟨q j,hq j hj,rfl⟩,?_⟩
    rintro x ⟨r,hr,rfl⟩
    exact hmax j hj r hr
  · intro J M hJ
    exact uncap_choices hJ hw hb hd hC hη hg hh (hcap J (3*M) hJ) hshift q hq

/-- Specialization to the identity conversion in Theorem 3.2.
The capped input on every interval concerns only one square at a time. -/
theorem square_moment {w K C : ℝ} {H : ℕ → ℕ → ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hcap : ∀ J M : ℕ, 1 ≤ J →
      ∑ n ∈ Ico J (J+M), 1 / H n 1 ^ 2 ≤ C * Real.log (1 + M))
    (hshift : BatchShift w 1 K 1 (fun j => H j 1) H) :
    ∃ E : ℕ → ℝ, Controls E H ∧ Moment E ((2 + w⁻¹ + K^2) * (1 + 6*C)) := by
  obtain ⟨E,hE,hs⟩ := uncap_all le_rfl hw zero_lt_one (le_refl 1) hC le_rfl
    (fun j hj => lt_of_lt_of_le zero_lt_one (hh j 1 hj le_rfl)) hh
    (fun J M hJ => by simpa [ray] using hcap J M hJ) hshift
  refine ⟨E,?_,?_⟩
  · intro j r hj hr
    have hl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    refine ⟨lt_of_lt_of_le zero_lt_one (hh j r hj hr), ?_⟩
    have hu : reciprocal 1 1 H j r ≤ E j := (hE j hj).2 ⟨r,hr,rfl⟩
    simpa [reciprocal, excess, max_eq_right hl] using hu
  · intro M _
    have hu := hs 1 M le_rfl
    rw [Nat.add_comm, Ico_add_one_right_eq_Icc] at hu
    simp only [ray, one_pow, one_mul, div_one, mul_one, show (1:ℝ)+1=2 by norm_num] at hu
    refine hu.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
      (by positivity)

end
end BorderRank.Density
