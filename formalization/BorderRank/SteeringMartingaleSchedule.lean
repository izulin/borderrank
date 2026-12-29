import BorderRank.SteeringMartingalePhase

/-!
# The size of the correction budget along the schedule

Write t=r^5 for time remaining at phase end. Its duration lies between
r^4/L and L r^4. We sum errors by telescoping 1/r. A second telescoping
bound pays for an extra test at one specified exit time a.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Phase
open Real Finset
open scoped Classical

/-- The extra test disappears after the chosen exit. -/
def extra (a t : ℝ) := if a ≤ t then a else 0
def weight (a δ r : ℝ) := r^4 + δ*extra a (r^5)
def reserve (a t : ℝ) := min 1 (a/t)

variable {a δ L C q r ε B : ℝ}

theorem extra_bounds (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extra a t ∧ extra a t ≤ t := by
  unfold extra
  split <;> constructor <;> linarith

theorem weight_pos (ha : 0 ≤ a) (hd : 0 ≤ δ) (hr : 0 < r) : 0 < weight a δ r :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hd (extra_bounds ha (by positivity)).1)

theorem weight_mono (ha : 0 ≤ a) (hd : 0 ≤ δ) (hr : 0 ≤ r) (hrq : r ≤ q) :
    weight a δ r ≤ weight a δ q := by
  apply add_le_add (pow_le_pow_left₀ hr hrq 4)
  apply mul_le_mul_of_nonneg_left _ hd
  unfold extra
  split_ifs <;> linarith [pow_le_pow_left₀ hr hrq 5]

/-- At any phase entrance, in unwhitened coordinates, a successful
test enforces the r^3 = s^(3/5) bound. -/
theorem shape_whole {x : Phase} (ha : 0 ≤ a) (hd : 0 ≤ δ) (hr : 0 < r)
    (h : shape (r^5) (weight a δ r) x ≤ 1) (i : Fin 3) :
    |x.y i| ≤ r^3 := by
  have h₁ := shape_bound (weight_pos ha hd hr) h i
  have h₂ : r^2 ≤ √(weight a δ r) := by
    rw [Real.le_sqrt (by positivity) (weight_pos ha hd hr).le]
    rw [← pow_mul]
    exact le_add_of_nonneg_right (mul_nonneg hd (extra_bounds ha (by positivity)).1)
  have h₃ := h₁.trans (one_div_le_one_div_of_le (by positivity) h₂)
  rw [abs_div,abs_of_pos (by positivity : 0 < r^5)] at h₃
  field_simp at h₃
  exact h₃

theorem shape_exit {x : Phase} (hd : 0 < δ) (hr : 0 < r)
    (h : shape (r^5) (weight (r^5) δ r) x ≤ 1) (i : Fin 3) :
    |x.y i| ≤ √(r^5)/√δ := by
  have h₁ := shape_bound (weight_pos (by positivity) hd.le hr) h i
  have h₂ : √δ * √(r^5) ≤ √(weight (r^5) δ r) := by
    rw [← sqrt_mul hd.le]
    exact sqrt_le_sqrt (by simp [weight,extra]; positivity)
  have h₃ := h₁.trans (one_div_le_one_div_of_le (by positivity) h₂)
  rw [abs_div,abs_of_pos (by positivity : 0 < r^5)] at h₃
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (by positivity : 0 < r^5))
  rw [← sq, sq_sqrt (by positivity)] -- normalize the second square root
  field_simp at h₃
  linarith

structure Step (L q r : ℝ) : Prop where
  lower : 1 ≤ r
  mono : r ≤ q
  ratio : q^5 ≤ 2*r^5
  left : r^4 ≤ L*(q^5-r^5)
  right : q^5-r^5 ≤ L*r^4

structure Control (C r ε : ℝ) (b : Bounds) : Prop where
  mean : b.A ≤ C
  second : b.U ≤ C*r^4
  trace : b.J ≤ C*r^2
  fourth : b.K ≤ C*r^8
  path : b.R ≤ C/r^2 + ε

theorem Step.pos (h : Step L q r) : 0 < r := zero_lt_one.trans_le h.lower

theorem Step.ratio' (h : Step L q r) : q ≤ 2*r := by
  have hr := h.pos
  by_contra! hn
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) hn.le 5
  linarith [h.ratio,show 0 < r^5 by positivity]

theorem Step.charge (h : Step L q r) (hL : 0 < L) :
    1/r^2 ≤ 160*L*(1/r-1/q) := by
  have hr := h.pos
  have hq := hr.trans_le h.mono
  have h₁ : q^5-r^5 ≤ (q-r)*(80*r^4) := by
    have h₂ : q^4 ≤ 16*r^4 := by
      have := pow_le_pow_left₀ hq.le h.ratio' 4
      linarith
    have h₃ : q^3*r ≤ q^4 := by
      linarith only [mul_le_mul_of_nonneg_left h.mono (show 0 ≤ q^3 by positivity)]
    have h₄ : q^2*r^2 ≤ q^4 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h.mono 2) (sq_nonneg q)]
    have h₅ : q*r^3 ≤ q^4 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h.mono 3) hq.le]
    have h₆ : q^4+q^3*r+q^2*r^2+q*r^3+r^4 ≤ 80*r^4 := by
      linarith [pow_le_pow_left₀ hr.le h.mono 4]
    linarith only [mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr h.mono)]
  have h₂ : 1 ≤ 80*L*(q-r) := by
    apply le_of_mul_le_mul_right _ (show 0 < r^4 by positivity)
    linarith only [h.left,mul_le_mul_of_nonneg_left h₁ hL.le]
  field_simp
  linarith only [h.ratio',mul_le_mul_of_nonneg_right h₂ hr.le]

theorem Step.extra_charge (h : Step L q r) (hL : 0 < L) (ha : 0 ≤ a) :
    extra a (r^5)/r^6 ≤ 2*L*(reserve a (r^5)-reserve a (q^5)) := by
  have hr := h.pos
  have hq := hr.trans_le h.mono
  have hrq := pow_le_pow_left₀ hr.le h.mono 5
  by_cases he : a ≤ r^5
  · have hf := he.trans hrq
    rw [extra,ite_eq_left he,reserve,reserve,min_eq_right ((div_le_one (by positivity)).mpr he),
      min_eq_right ((div_le_one (by positivity)).mpr hf)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h.ratio ha,
      mul_le_mul_of_nonneg_left h.left (show 0 ≤ a*r by positivity)]
  · rw [extra,ite_eq_right he,zero_div]
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (min_le_min le_rfl (div_le_div_of_nonneg_left ha (by positivity) hrq))

theorem weight_estimate (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : 1 ≤ r)
    (hrq : r ≤ q) : weight a δ r * (1 / √(weight a δ q)) ≤ 2*r^3 := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hp := weight_pos ha hd hr'
  have hm : δ*extra a (r^5) ≤ r^5 := by
    obtain ⟨hx,hy⟩ := extra_bounds ha (show 0 ≤ r^5 by positivity)
    exact (mul_le_of_le_one_left hx hd').trans hy
  have h₁ : √(weight a δ r) ≤ 2*r^3 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    unfold weight
    linarith [pow_le_pow_right₀ hr (show 4 ≤ 6 by decide),
      pow_le_pow_right₀ hr (show 5 ≤ 6 by decide),show 0 ≤ r^6 by positivity]
  apply le_trans _ h₁
  rw [mul_one_div,div_le_iff₀ (sqrt_pos.mpr (weight_pos ha hd (hr'.trans_le hrq)))]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (weight_mono ha hd hr'.le hrq)) (sqrt_nonneg _))
  rw [← sq,sq_sqrt hp.le]

theorem shape_cost {b : Bounds} (h : Step L q r) (hc : Control C r ε b)
    (_hC : 0 ≤ C) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    3*weight a δ r*(2*(1/√(weight a δ q))*(b.A/r^5) + b.U/(r^5)^2) ≤
      15*C/r^2 + 3*C*δ*(extra a (r^5)/r^6) := by
  have hr := h.pos
  have h₁ : weight a δ r * (1 / √(weight a δ q)) * (b.A/r^5) ≤ 2*C/r^2 := by
    apply le_trans (mul_le_mul (weight_estimate ha hd hd' h.lower h.mono)
      (div_le_div_of_nonneg_right hc.mean (show 0 ≤ r^5 by positivity))
      (div_nonneg b.pos.1 (by positivity)) (by positivity))
    field_simp
    exact le_rfl
  have h₂ : weight a δ r * (b.U/(r^5)^2) ≤ C/r^2 + C*δ*(extra a (r^5)/r^6) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc.second (sq_nonneg (r^5))) (weight_pos ha hd hr).le)
    unfold weight
    apply le_of_eq
    field_simp
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem price_cost {b : Bounds} (h : Step L q r) (hc : Control C r ε b)
    (hC : 0 ≤ C) (hB : 1 ≤ B) :
    (2*B*(b.J/(4*r^5)+((q^5-r^5)/r^5)^2/2) +
    (2*((q^5-r^5)/(2*r^5))^2 + 2*(b.K/(4*r^5)^2)))/B^2 + 2*(b.R/B) ≤
      (4*C + 2*L^2)/r^2 + 2*(ε/B) := by
  have hr := h.pos
  have hB' : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨_,_,hj,hk,_⟩ := b.pos
  have hl : ((q^5-r^5)/r^5)^2 ≤ L^2 / r^2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le h.mono 5))
      (by positivity)) (by field_simp; linarith only [h.right]) 2
  have hj' : b.J/(4*r^5) ≤ C/(4*r^2) := by
    apply le_trans (div_le_div_of_nonneg_right hc.trace (show 0 ≤ 4*r^5 by positivity))
    field_simp
    exact le_mul_of_one_le_right hC h.lower
  have hk' : b.K/(4*r^5)^2 ≤ C/(16*r^2) := by
    apply le_trans (div_le_div_of_nonneg_right hc.fourth (sq_nonneg _))
    field_simp
    norm_num
  have hr' : b.R/B ≤ C/r^2 + ε/B := by
    apply le_trans (div_le_div_of_nonneg_right hc.path hB'.le)
    rw [add_div]
    exact add_le_add (div_le_self (by positivity) hB) le_rfl
  let X := b.J/(4*r^5)+((q^5-r^5)/r^5)^2/2
  let Y := 2*((q^5-r^5)/(2*r^5))^2 + 2*(b.K/(4*r^5)^2)
  have hmain : (2*B*X+Y)/B^2 ≤ 2*X+Y := by
    rw [div_le_iff₀ (by positivity),add_mul]
    have hx : 0 ≤ X := by unfold X; positivity
    have hy : 0 ≤ Y := by unfold Y; positivity
    have hsq : B ≤ B^2 := by nlinarith
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left hsq hx])
      (le_mul_of_one_le_right hy (hB.trans hsq))
  unfold X Y at hmain
  rw [show ((q^5-r^5)/(2*r^5))^2 = ((q^5-r^5)/r^5)^2/4 by field_simp; ring] at hmain ⊢
  have hx := show 0 ≤ C/r^2 by positivity
  have hy := show 0 ≤ L^2/r^2 by positivity
  apply le_trans (add_le_add hmain (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 2)))
  rw [show C/(4*r^2)= (C/r^2)/4 by ring] at hj'
  rw [show C/(16*r^2)=(C/r^2)/16 by ring] at hk'
  simp only [div_eq_mul_inv] at hl hj' hk' hx hy ⊢
  linarith only [hl,hj',hk',hx,hy]

def budget (C L a δ r : ℝ) :=
  (19*C+2*L^2)*(160*L)*(1/r) + 6*C*δ*L*reserve a (r^5)

theorem charge_le {b : Bounds} (h : Step L q r) (hc : Control C r ε b)
    (hC : 0 ≤ C) (hL : 0 < L) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    cost B (q^5) (r^5) (weight a δ q) (weight a δ r) b ≤
      budget C L a δ r - budget C L a δ q + 2/B*ε := by
  have h₁ := shape_cost h hc hC ha hd hd'
  have h₂ := price_cost h hc hC hB
  have h₃ := mul_le_mul_of_nonneg_left (h.charge hL) (show 0 ≤ 19*C+2*L^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (h.extra_charge hL ha) (show 0 ≤ 3*C*δ by positivity)
  unfold cost budget
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem total_charge {N : ℕ} {r ε : ℕ → ℝ} {b : ℕ → Bounds}
    (hr : ∀ j ≤ N, 0 < r j)
    (hs : ∀ j < N, Step L (r j) (r (j+1)))
    (hc : ∀ j < N, Control C (r (j+1)) (ε j) (b j))
    (hC : 0 ≤ C) (hL : 0 < L) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (∑ j ∈ range N, cost B (r j^5) (r (j+1)^5) (weight a δ (r j))
      (weight a δ (r (j+1))) (b j)) ≤
      (19*C+2*L^2)*(160*L)*(1/r N) + 6*C*δ*L + 2/B * ∑ j ∈ range N, ε j := by
  apply le_trans (sum_le_sum (fun j hj => charge_le (hs j (mem_range.mp hj))
    (hc j (mem_range.mp hj)) hC hL hB ha hd hd'))
  rw [sum_add_distrib,← mul_sum,sum_range_sub (fun j => budget C L a δ (r j))]
  apply add_le_add _ le_rfl
  have h₀ : 0 ≤ reserve a (r 0^5) :=
    le_min zero_le_one (div_nonneg ha (pow_nonneg (hr 0 (Nat.zero_le _)).le 5))
  apply le_trans (sub_le_self _ (show 0 ≤ budget C L a δ (r 0) by
    have h := hr 0 (Nat.zero_le _)
    unfold budget
    positivity))
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (min_le_left _ _))

/-- The good paths have probability at least one half. The sufficient
choices separate the large terminal scale, small exit weight, and large
price tolerance. Nothing here grows with the starting scale. -/
theorem half_survive {N : ℕ} {r ε : ℕ → ℝ} {b : ℕ → Bounds}
    {p : Triple} {next : ℕ → Phase → Law Phase}
    (hr : ∀ j ≤ N, 0 < r j)
    (hs : ∀ j < N, Step L (r j) (r (j+1)))
    (hc : ∀ j < N, Control C (r (j+1)) (ε j) (b j))
    (hC : 0 ≤ C) (hL : 0 < L) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ j < N, ∀ x, test p (r 0^5) B (r j^5) (weight a δ (r j)) x →
      Moments p (r j^5) (r (j+1)^5) x (next j x) (b j))
    (hscale : 8*(19*C+2*L^2)*(160*L) ≤ r N)
    (hweight : 48*C*δ*L ≤ 1) (hprice : 16 * (∑ j ∈ range N, ε j) ≤ B)
    (x : Phase) (hx : charge p (r 0^5) B (r 0^5) (weight a δ (r 0)) x ≤ 1/8) :
    1/2 ≤ Law.survive next (fun j => test p (r 0^5) B (r j^5) (weight a δ (r j))) N 0 x := by
  have hB' : 0 < B := by linarith
  apply le_trans _ (survival (s := fun j => r j^5) (w := fun j => weight a δ (r j))
    hB' (fun j hj => pow_pos (hr j hj) _) (fun j hj => weight_pos ha hd (hr j hj))
    (fun j hj => pow_le_pow_left₀ (hr _ hj).le (hs j hj).mono 5)
    (fun j hj => weight_mono ha hd (hr _ hj).le (hs j hj).mono)
    hm x)
  have h₁ : (19*C+2*L^2)*(160*L)*(1/r N) ≤ 1/8 := by
    have hp := hr N le_rfl
    field_simp
    linarith
  have h₂ : 2/B * (∑ j ∈ range N, ε j) ≤ 1/8 := by
    field_simp
    linarith
  linarith only [h₁,h₂,hweight,hx,total_charge hr hs hc hC hL hB ha hd hd']

end BorderRank.Steering.Phase
