import BorderRank.TripodSelection
import BorderRank.Common
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Appendix B. Normalizing a split by the center price

Dividing the price by the center bound of the allocated format makes
the power mean inequality an ordinary conditional expectation.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace BorderRank.Tripod.Walk
open Real
universe u
variable {K : Type u} [Field K] {h : Arms}

abbrev Size := Leg → ℕ
def Positive (b : Size) := ∀ i, 0 < b i
def cost (h : Arms) (b : Size) := (b 0:ℝ)^h.X * (b 1:ℝ)^h.Y * (b 2:ℝ)^h.Z
def normalizedPhi (s : Contact K h) (D : Tensor K) (b : Size) := s.phi D b / cost h b

variable {b x y : Size} {i : Leg} {a : ℝ}

theorem Positive.real (p : Positive b) (i : Leg) : 0 < (b i:ℝ) := by exact_mod_cast p i

theorem cost_pos (h : Arms) (p : Positive b) : 0 < cost h b := by
  unfold cost
  exact mul_pos (mul_pos (rpow_pos_of_pos (p.real _) _) (rpow_pos_of_pos (p.real _) _))
    (rpow_pos_of_pos (p.real _) _)

theorem normalized_nonneg (s : Contact K h) (D : Tensor K) (b : Size) :
    0 ≤ normalizedPhi s D b := div_nonneg (s.phi_nonneg _ _) (by unfold cost; positivity)

theorem opposite_le (h : Arms) (i : Leg) : opposite h i ≤ 1 := by
  have hx := (div_lt_one h.Xpos).mp h.tlt
  have hy := (div_lt_one h.Ypos).mp h.ult
  have hz := (div_lt_one h.Zpos).mp h.vlt
  unfold opposite
  split_ifs <;> linarith [h.length]

theorem leg_cases (i : Leg) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

/-- 'part' records the fraction of each private space in a split. -/
structure Part (i : Leg) (a : ℝ) (b x : Size) : Prop where
  shared : x i = b i
  other : ∀ k, k ≠ i → (x k:ℝ) = a * b k

theorem Part.cost_eq (p : Part i a b x) (h : Arms) (ha : 0 < a) :
    cost h x = a^(opposite h i) * cost h b := by
  unfold cost
  rcases leg_cases i with rfl|rfl|rfl
  · rw [p.shared,p.other 1 (by decide),p.other 2 (by decide)]
    norm_num [opposite,mul_rpow ha.le (Nat.cast_nonneg _),rpow_add ha]
    ring
  · rw [p.shared,p.other 0 (by decide),p.other 2 (by decide)]
    norm_num [opposite,mul_rpow ha.le (Nat.cast_nonneg _),rpow_add ha]
    ring
  · rw [p.shared,p.other 0 (by decide),p.other 1 (by decide)]
    norm_num [opposite,mul_rpow ha.le (Nat.cast_nonneg _),rpow_add ha]
    ring

theorem Part.pos (p : Part i a b x) (ha : 0 < a) (pb : Positive b) :
    Positive x := by
  intro k
  by_cases e : k=i
  · subst k; rw [p.shared]; exact pb _
  · have r := p.other k e
    have hx : 0 < (x k:ℝ) := r.symm ▸ mul_pos ha (pb.real _)
    exact_mod_cast hx

theorem private_sum (p : Part i (1-a) b x) (q : Part i a b y) (k : Leg) (e : k ≠ i) :
    x k + y k = b k := by
  have eq : (x k:ℝ) + (y k:ℝ) = b k := by rw [p.other k e,q.other k e]; ring
  exact_mod_cast eq

private theorem cancel (p : Part i a b x) (ha : 0 < a) (s : Contact K h)
    (D : Tensor K) :
    a * normalizedPhi s D x ^ (1/opposite h i) =
      s.phi D x ^ (1/opposite h i) / cost h b ^ (1/opposite h i) := by
  have hp := opposite_pos h i
  have nc : 0 ≤ cost h b := by unfold cost; positivity
  have nx : 0 ≤ cost h x := by unfold cost; positivity
  unfold normalizedPhi
  rw [div_rpow (s.phi_nonneg _ _) nx,p.cost_eq h ha,
    mul_rpow (rpow_nonneg ha.le _) nc,one_div,rpow_rpow_inv ha.le hp.ne',
    ← mul_div_assoc,mul_div_mul_left _ _ ha.ne']

theorem phi_mean [Infinite K] (s : Contact K h) (li : s.Li i)
    (ha : 0 < a) (ha' : a < 1) (p : Part i (1-a) b x) (q : Part i a b y)
    {D A B : Tensor K} (joint : Joint i D A B b x y) :
    (1-a) * normalizedPhi s A x + a * normalizedPhi s B y ≤ normalizedPhi s D b := by
  have hb := sub_pos.mpr ha'
  have hi := opposite_pos h i
  have f := normalized_nonneg s A x
  have g := normalized_nonneg s B y
  have c := (convexOn_rpow ((one_le_div hi).mpr (opposite_le h i))).2
    (show normalizedPhi s A x ∈ Set.Ici (0:ℝ) from f)
    (show normalizedPhi s B y ∈ Set.Ici (0:ℝ) from g) hb.le ha.le (by ring)
  simp only [smul_eq_mul] at c
  rw [cancel p hb s A,cancel q ha s B,← add_div] at c
  apply (rpow_le_rpow_iff (by positivity) (normalized_nonneg ..)
    (show 0 < 1 / opposite h i by positivity)).mp
  unfold normalizedPhi
  rw [div_rpow (s.phi_nonneg D b) (by unfold cost; positivity)]
  exact c.trans (div_le_div_of_nonneg_right (s.phi_child li joint) (by unfold cost; positivity))

theorem phi_mono (s : Contact K h) {D E : Tensor K} (he : D ⊵ E) (b : Size) :
    normalizedPhi s E b ≤ normalizedPhi s D b := by
  apply div_le_div_of_nonneg_right _ (show 0 ≤ cost h b by unfold cost; positivity)
  apply csSup_le (s.prices_ne E (box b))
  rintro _ ⟨m,rfl⟩
  exact s.deg_le_phi (he.map m)

/-- Rounding each target up has uniformly bounded cost. -/
def roundCap (c : Leg → ℝ) (i : Leg) : ℕ := ⌈exp (c i)⌉₊
theorem roundCap_pos (c : Leg → ℝ) : Positive (roundCap c) :=
  fun _ => Nat.ceil_pos.mpr (exp_pos _)

theorem roundCap_cost (h : Arms) {c : Leg → ℝ} (hc : ∀ i, 0 ≤ c i) :
    cost h (roundCap c) ≤ exp (price h c + 2) := by
  have bd (i : Leg) (w : ℝ) (hw : 0 < w) :
      (roundCap c i : ℝ)^w ≤ exp (w*c i+w) := by
    rw [rpow_def_of_pos ((roundCap_pos c).real i),exp_le_exp]
    have r : exp (c i) ≥ 1 := one_le_exp_iff.mpr (hc i)
    have u := Nat.ceil_lt_add_one (exp_pos (c i)).le
    have he : (roundCap c i : ℝ) ≤ exp (c i+1) := by
      rw [exp_add]
      unfold roundCap
      nlinarith only [r,u,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (c i)).le]
    have hl := log_le_log ((roundCap_pos c).real i) he
    rw [log_exp] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hw.le]
  unfold cost
  refine le_trans (mul_le_mul (mul_le_mul (bd 0 _ h.Xpos) (bd 1 _ h.Ypos)
      (by positivity) (by positivity)) (bd 2 _ h.Zpos) (by positivity) (by positivity)) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold price
  linarith only [h.length_le]

theorem cost_mul (h : Arms) (b x : Size) :
    cost h (fun k => b k * x k) = cost h b * cost h x := by
  simp only [cost,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- The ratio of the current allocated dimension to the dimension of
the current matrix multiplication leg. -/
def Fits (c : Leg → ℝ) (t : State) (d b : Size) :=
  ∀ i, (b i : ℝ) * exp (t.d i) = d i * (roundCap c i : ℝ)

theorem Fits.terminal {c : Leg → ℝ} {t : State} {d : Size} (fit : Fits c t d b)
    (ok : ∀ i, t.d i ≤ c i) (i : Leg) : d i ≤ b i := by
  have exp_le : exp (t.d i) ≤ (roundCap c i:ℝ) :=
    (exp_le_exp.mpr (ok _)).trans (Nat.le_ceil _)
  have e := mul_le_mul_of_nonneg_left exp_le (Nat.cast_nonneg (α:=ℝ) (b i))
  rw [fit i] at e
  exact_mod_cast le_of_mul_le_mul_right e ((roundCap_pos c).real _)

theorem Fits.cost_eq {c : Leg → ℝ} {t : State} {d : Size} (fit : Fits c t d b) (h : Arms) :
    cost h b * exp (price h t.d) = cost h d * cost h (roundCap c) := by
  have eq (i : Leg) (w : ℝ) :
      (b i : ℝ)^w * exp (w*t.d i) = (d i : ℝ)^w * (roundCap c i:ℝ)^w := by
    rw [mul_comm w,exp_mul, ← mul_rpow (Nat.cast_nonneg _) (exp_pos _).le,
      fit i,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  unfold cost price
  rw [exp_add,exp_add]
  calc
    _ = ((b 0:ℝ)^h.X * exp (h.X*t.d 0)) * ((b 1:ℝ)^h.Y * exp (h.Y*t.d 1)) *
          ((b 2:ℝ)^h.Z * exp (h.Z*t.d 2)) := by ring
    _ = _ := by rw [eq,eq,eq]; ring

end BorderRank.Tripod.Walk
