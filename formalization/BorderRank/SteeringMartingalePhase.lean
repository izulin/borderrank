import BorderRank.SteeringMartingale

/-!
# Simultaneous correction of shape and price

The proof works with the original three-coordinate form of the shape
energy in Steering. The shape charge has a decreasing weight w. Choosing
w(s)=s^(4/5) throughout, or increasing it to at least s*/B² until a
specified exit s*, respectively controls all prefixes and that one exit.
The price charge clips the squared error at one. Clipping only requires
an absolute first moment for the accumulated pathwise price residual.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real Finset

structure Phase where
  y : Triple
  price : ℝ

namespace Phase

def bias (s : ℝ) (x : Phase) : Triple := fun i => -x.y i / (2*s)
def noise (s t : ℝ) (x z : Phase) : Triple := fun i => z.y i - t/s*x.y i
def paid (L s : ℝ) : ℝ := L-s-(log L-log s)/2
def error (p : Triple) (L s : ℝ) (x : Phase) : ℝ := x.price - paid L s - potential p x.y s
def residual (p : Triple) (s t : ℝ) (x z : Phase) : ℝ :=
  z.price-x.price-(s-t) - priceChange p (bias s x) (noise s t x z) (s-t)
def fluct (p : Triple) (s t : ℝ) (x z : Phase) : ℝ :=
  (log s-log t)/2 - quad p (noise s t x z)/(4*t)

theorem noise_update {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : Phase) (i : Fin 3) :
    z.y i/t = x.y i/s + noise s t x z i/t := by
  unfold noise
  field_simp
  ring

theorem error_update {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p : Triple) (L : ℝ) (x z : Phase) :
    error p L t z = error p L s x + fluct p s t x z + residual p s t x z := by
  have h₁ : (fun i => -2*s*bias s x i) = x.y := by
    funext i
    unfold bias
    field_simp
  have h₂ : (fun i => -2*t*bias s x i + noise s t x z i) = z.y := by
    funext i
    unfold bias noise
    field_simp
    ring
  have h := potential_step p (bias s x) (noise s t x z) hs ht
  rw [h₁,h₂] at h
  unfold error paid fluct residual
  linarith

def clip (v : ℝ) : ℝ := min 1 (v^2)

/-- This estimate is valid even for arbitrarily large residuals. -/
theorem clip_shift (u v : ℝ) : clip (u+v) ≤ u^2 + 2*|v| := by
  let a := |u+v|
  have h := abs_add_le u v
  by_cases ha : 1 ≤ a
  · apply le_trans (min_le_left _ _)
    nlinarith [sq_nonneg (|u|-1),sq_abs u,show 1 ≤ |u|+|v| from ha.trans h]
  · apply le_trans (min_le_right _ _)
    have h₁ : |u+v| ≤ 1 := le_of_not_ge ha
    have h₂ := mul_le_mul_of_nonneg_left h (abs_nonneg (u+v))
    have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg v)
    nlinarith only [h₂,h₃,sq_abs u,sq_abs (u+v),sq_nonneg (|u+v|-|u|)]

def shape (s w : ℝ) (x : Phase) : ℝ := ∑ i, w*(x.y i/s)^2

def charge (p : Triple) (L B s w : ℝ) (x : Phase) : ℝ :=
  shape s w x + clip (error p L s x / B)

def test (p : Triple) (L B s w : ℝ) (x : Phase) : Prop :=
  shape s w x ≤ 1 ∧ |error p L s x| ≤ B

theorem shape_nonneg {w : ℝ} (hw : 0 ≤ w) (s : ℝ) (x : Phase) :
    0 ≤ shape s w x := sum_nonneg (fun _ _ => by positivity)

theorem charge_nonneg {w : ℝ} (hw : 0 ≤ w) (p : Triple) (L B s : ℝ) (x : Phase) :
    0 ≤ charge p L B s w x :=
  add_nonneg (shape_nonneg hw s x) (le_min zero_le_one (sq_nonneg _))

theorem failed_test {w B s L : ℝ} {p : Triple} {x : Phase}
    (hw : 0 ≤ w) (hB : 0 < B) (h : ¬test p L B s w x) :
    1 ≤ charge p L B s w x := by
  unfold charge
  by_cases hh : shape s w x ≤ 1
  · have he : B ≤ |error p L s x| := le_of_not_ge (fun he => h ⟨hh,he⟩)
    apply le_add_of_nonneg_of_le (shape_nonneg hw _ _)
    apply le_min le_rfl
    rw [div_pow,le_div_iff₀ (by positivity),one_mul,← sq_abs (error _ _ _ _)]
    exact pow_le_pow_left₀ hB.le he 2
  · exact le_add_of_le_of_nonneg (le_of_not_ge hh) (le_min zero_le_one (sq_nonneg _))

theorem shape_bound {s w : ℝ} {x : Phase} (hw : 0 < w) (h : shape s w x ≤ 1)
    (i : Fin 3) : |x.y i/s| ≤ 1/√w := by
  have h₁ := (single_le_sum (f := fun k => w*(x.y k/s)^2)
    (fun _ _ => by positivity) (mem_univ i)).trans h
  rw [le_div_iff₀ (sqrt_pos.mpr hw)]
  have h₂ : (|x.y i/s| * √w)^2 ≤ 1 := by
    rw [mul_pow,sq_abs,sq_sqrt hw.le,mul_comm]
    exact h₁
  nlinarith

theorem shape_drift {s t w v A U : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : 0 < w) (hv : 0 ≤ v) (hvw : v ≤ w)
    (x : Phase) (μ : Law Phase) (h : shape s w x ≤ 1)
    (hm : ∀ i, |μ.expect (fun z => noise s t x z i)| ≤ A)
    (hu : ∀ i, μ.expect (fun z => (noise s t x z i)^2) ≤ U) :
    μ.expect (shape t v) ≤ shape s w x + 3 * v * (2*(1/√w)*(A/t) + U/t^2) := by
  unfold shape
  rw [Law.expect_sum]
  let T := v * (2*(1/√w)*(A/t) + U/t^2)
  have he : 3 * v * (2*(1/√w)*(A/t) + U/t^2) = ∑ _i : Fin 3, T := by
    simp [T,mul_assoc]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [noise_update hs ht x, Law.expect_mul, Law.expect_sq_add, div_pow,
    Law.expect_div]
  have hab : |μ.expect (fun z => noise s t x z i)/t| ≤ A/t := by
    rw [abs_div,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (hm _) ht.le
  have hm' : (x.y i/s)*(μ.expect (fun z => noise s t x z i)/t) ≤ (1/√w)*(A/t) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (shape_bound hw h i) hab (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hm' hv
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hu i) (sq_nonneg t)) hv
  have h₃ := mul_le_mul_of_nonneg_right hvw (sq_nonneg (x.y i/s))
  rw [div_pow] at h₃
  unfold T
  linarith only [h₁,h₂,h₃]

theorem clipped_drift {x B m V R : ℝ} (hB : 0 < B) (hx : |x| ≤ B)
    {α : Type*} (μ : Law α) (f r : α → ℝ)
    (hm : |μ.expect f| ≤ m)
    (hv : μ.expect (fun z => f z ^ 2) ≤ V)
    (hr : μ.expect (fun z => |r z|) ≤ R) :
    μ.expect (fun z => clip ((x+f z+r z)/B)) ≤
      clip (x/B) + ((2*B*m + V)/B^2 + 2*(R/B)) := by
  have hc : clip (x/B) = (x/B)^2 := by
    apply min_eq_right
    rw [div_pow,div_le_iff₀ (by positivity),one_mul,← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hx' : x * μ.expect f ≤ B*m := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hx hm (abs_nonneg _) hB.le
  apply le_trans (μ.mono (g := fun z => ((x+f z)/B)^2 + 2*(|r z|/B)) (fun z => by
    rw [add_div]
    simpa only [abs_div,abs_of_pos hB] using clip_shift ((x+f z)/B) (r z/B)))
  simp only [hc,Law.expect_add,div_pow,Law.expect_div,Law.expect_mul,Law.expect_sq_add]
  rw [← add_assoc (x^2/B^2), ← add_div]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hB.le) (by norm_num))

theorem fluct_mean {s t J : ℝ} (ht : 0 < t) (hst : t ≤ s)
    (p : Triple) (x : Phase) (μ : Law Phase)
    (hj : |μ.expect (fun z => quad p (noise s t x z)) - 2*(s-t)| ≤ J) :
    |μ.expect (fluct p s t x)| ≤ J/(4*t) + ((s-t)/t)^2/2 := by
  have h₁ := div_le_div_of_nonneg_right hj (show 0 ≤ 4*t by positivity)
  rw [← abs_of_pos (show 0 < 4*t by positivity)] at h₁
  rw [← abs_div,abs_of_pos (show 0 < 4*t by positivity),
    sub_div,show 2*(s-t)/(4*t) = (s-t)/(2*t) by field_simp; ring] at h₁
  obtain ⟨hl,hu⟩ := log_charge ht hst
  unfold fluct
  rw [Law.expect_sub,Law.expect_const,Law.expect_div]
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith

theorem fluct_sq {s t K : ℝ} (ht : 0 < t) (hst : t ≤ s)
    (p : Triple) (x : Phase) (μ : Law Phase)
    (hk : μ.expect (fun z => (quad p (noise s t x z))^2) ≤ K) :
    μ.expect (fun z => fluct p s t x z ^ 2) ≤
      2*((s-t)/(2*t))^2 + 2*(K/(4*t)^2) := by
  let a := (log s-log t)/2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (log_le_log ht hst)) (by norm_num)
  have hb : a ≤ (s-t)/(2*t) := sub_nonneg.mp (log_charge ht hst).1
  apply le_trans (μ.mono (g := fun z => 2*((s-t)/(2*t))^2 +
     2*((quad p (noise s t x z))^2/(4*t)^2)) (fun z => by
    rw [← div_pow]
    unfold fluct
    unfold a at *
    nlinarith only [pow_le_pow_left₀ ha hb 2,
      sq_nonneg ((log s-log t)/2 + quad p (noise s t x z)/(4*t))]))
  rw [Law.expect_add,Law.expect_const,Law.expect_mul,Law.expect_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hk (sq_nonneg _)) (by norm_num))

/-- A phase uses five scalar bounds, in order, on the coordinate means
and second moments, quadratic mean error and second moment, and price
residual. All moments are conditional on this particular entry. -/
structure Bounds where
  A : ℝ
  U : ℝ
  J : ℝ
  K : ℝ
  R : ℝ
  pos : 0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ J ∧ 0 ≤ K ∧ 0 ≤ R

def Moments (p : Triple) (s t : ℝ) (x : Phase) (μ : Law Phase) (b : Bounds) : Prop :=
  (∀ i, |μ.expect (fun z => noise s t x z i)| ≤ b.A) ∧
  (∀ i, μ.expect (fun z => noise s t x z i ^ 2) ≤ b.U) ∧
  |μ.expect (fun z => quad p (noise s t x z)) - 2*(s-t)| ≤ b.J ∧
  μ.expect (fun z => (quad p (noise s t x z))^2) ≤ b.K ∧
  μ.expect (fun z => |residual p s t x z|) ≤ b.R

def cost (B s t w v : ℝ) (b : Bounds) : ℝ :=
  3*v*(2*(1/√w)*(b.A/t) + b.U/t^2) +
  ((2*B*(b.J/(4*t) + ((s-t)/t)^2/2) +
    (2*((s-t)/(2*t))^2 + 2*(b.K/(4*t)^2)))/B^2 + 2*(b.R/B))

theorem cost_nonneg {B s t w v : ℝ} (hB : 0 < B) (ht : 0 < t) (hv : 0 ≤ v) (b : Bounds) :
    0 ≤ cost B s t w v b := by
  obtain ⟨hA,hU,hJ,hK,hR⟩ := b.pos
  unfold cost
  positivity

theorem drift {B L s t w v : ℝ} {p : Triple} {x : Phase} {μ : Law Phase} {b : Bounds}
    (hB : 0 < B) (ht : 0 < t) (hst : t ≤ s)
    (hv : 0 < v) (hvw : v ≤ w)
    (hx : test p L B s w x) (hm : Moments p s t x μ b) :
    μ.expect (charge p L B t v) ≤ charge p L B s w x + cost B s t w v b := by
  obtain ⟨hA,hU,hJ,hK,hR⟩ := hm
  have hs := ht.trans_le hst
  have h₁ := shape_drift hs ht (hv.trans_le hvw) hv.le hvw x μ hx.1 hA hU
  have h₂ := clipped_drift hB hx.2 μ (fluct p s t x) (residual p s t x)
    (fluct_mean ht hst p x μ hJ) (fluct_sq ht hst p x μ hK) hR
  unfold charge cost
  rw [Law.expect_add]
  simp only [error_update hs ht p L x]
  linarith only [h₁,h₂]

/-- Simultaneous control at every phase boundary. This is a quantitative
form of the stopped argument in Appendix F, including the logarithmic
charge log(L/s)/2. -/
theorem survival {B : ℝ} (hB : 0 < B) {N : ℕ} {s w : ℕ → ℝ} {b : ℕ → Bounds}
    {p : Triple} {next : ℕ → Phase → Law Phase}
    (hs : ∀ j ≤ N, 0 < s j) (hw : ∀ j ≤ N, 0 < w j)
    (hds : ∀ j < N, s (j+1) ≤ s j) (hdw : ∀ j < N, w (j+1) ≤ w j)
    (hm : ∀ j < N, ∀ x, test p (s 0) B (s j) (w j) x →
      Moments p (s j) (s (j+1)) x (next j x) (b j)) (x : Phase) :
    1 - charge p (s 0) B (s 0) (w 0) x -
      (∑ j ∈ range N, cost B (s j) (s (j+1)) (w j) (w (j+1)) (b j)) ≤
      Law.survive next (fun j => test p (s 0) B (s j) (w j)) N 0 x := by
  have h := Law.maximal (N := N) (next := next)
    (test := fun j => test p (s 0) B (s j) (w j))
    (V := fun j => charge p (s 0) B (s j) (w j))
    (c := fun j => cost B (s j) (s (j+1)) (w j) (w (j+1)) (b j))
    (fun j hj => cost_nonneg hB (hs _ hj) (hw _ hj).le _)
    (fun j hj => charge_nonneg (hw j hj).le _ _ _ _)
    (fun j hj _ => failed_test (hw j hj).le hB)
    (fun j hj y hy => drift hB (hs _ hj) (hds j hj) (hw _ hj) (hdw j hj) hy (hm j hj y hy))
    (show 0+N ≤ N by omega) x
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using h

end Phase
end BorderRank.Steering
