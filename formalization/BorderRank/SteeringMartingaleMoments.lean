import BorderRank.SteeringMartingaleTrace
import BorderRank.SteeringMartingaleSchedule

/-! # Transfer the martingale moments to the corrected shape coordinate -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real
namespace Law
variable {α : Type*}

def map (μ : Law α) {β : Type*} (f : α → β) : Law β := μ.bind (fun a => .pure (f a))

@[simp] theorem expect_map (μ : Law α) {β : Type*} (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (fun x => g (f x)) := by
  rw [map,expect_bind]
  rfl

theorem abs_expect (μ : Law α) (f : α → ℝ) :
    |μ.expect f| ≤ μ.expect (fun x => |f x|) := by
  rw [abs_le]
  have h := μ.mono (f := fun x => -1*f x) (g := fun x => |f x|)
    (fun x => by simpa only [neg_one_mul] using neg_le_abs (f x))
  rw [expect_mul,neg_one_mul] at h
  exact ⟨neg_le.mp h,μ.mono (fun x => le_abs_self _)⟩

theorem approx_moments (μ : Law α) (m e : α → ℝ) {U K D : ℝ}
    (h₁ : μ.expect m = 0) (h₂ : μ.expect (fun x => (m x)^2) ≤ U)
    (h₄ : μ.expect (fun x => (m x)^4) ≤ K)
    (ha : μ.expect (fun x => (e x-m x)^4) ≤ D) :
    |μ.expect e| ≤ 1+D ∧
    μ.expect (fun x => (e x)^2) ≤ 2*U+2*(1+D) ∧
    μ.expect (fun x => (e x)^4) ≤ 8*(K+D) := by
  have h (x : α) : (e x-m x)^2 ≤ 1+(e x-m x)^4 := by
    nlinarith only [sq_nonneg ((e x-m x)^2-1/2)]
  refine ⟨?_,?_,?_⟩
  · have he : μ.expect (fun x => e x - m x) = μ.expect e := by rw [expect_sub,h₁,sub_zero]
    rw [← he]
    apply le_trans (μ.abs_expect _)
    apply le_trans (μ.mono (g := fun x => 1+(e x-m x)^4) (fun x => by
      have hl : |e x-m x| ≤ 1 ∨ 1 ≤ |e x-m x| := le_total _ _
      rcases hl with hl | hl
      · exact le_add_of_le_of_nonneg hl (by positivity)
      · nlinarith only [hl,sq_abs (e x-m x),h x]))
    rw [expect_add,expect_const]
    linarith
  · apply le_trans (μ.mono (g := fun x => 2*(m x)^2+2*(1+(e x - m x)^4))
      (fun x => by linarith only [h x,sq_nonneg (e x - 2*m x)]))
    simp only [expect_add,expect_mul,expect_const]
    linarith
  · apply le_trans (μ.mono (g := fun x => 8*((m x)^4+(e x-m x)^4)) (fun x => by
      have h' : (e x)^2 ≤ 2*((m x)^2+(e x-m x)^2) := by nlinarith [sq_nonneg (e x-2*m x)]
      linarith only [pow_le_pow_left₀ (sq_nonneg _) h' 2,
        sq_nonneg ((m x)^2-(e x-m x)^2)]))
    rw [expect_mul,expect_add]
    linarith

theorem product_budget (μ : Law α) {u : ℝ} (hu : 0 < u) (f g : α → ℝ) :
    |μ.expect (fun x => f x*g x)| ≤
      μ.expect (fun x => (f x)^2)/u + u*μ.expect (fun x => (g x)^2) := by
  apply le_trans (μ.abs_expect _)
  rw [← expect_div,← expect_mul,← expect_add]
  apply μ.mono
  intro x
  rw [abs_mul, ← sq_abs (f x),← sq_abs (g x)]
  have h₁ := sq_nonneg (|f x|-u*|g x|)
  have h₂ := mul_nonneg (abs_nonneg (f x)) (mul_nonneg hu.le (abs_nonneg (g x)))
  rw [← div_le_div_iff_of_pos_right (show 0 < (1:ℝ) by norm_num)]
  field_simp
  linarith only [h₁,h₂]

theorem approx_cross (μ : Law α) {u U D : ℝ} (hu : 0 < u)
    (m n e f : α → ℝ) (hm : μ.expect (fun x => (m x)^2) ≤ U)
    (hn : μ.expect (fun x => (f x)^2) ≤ U)
    (he : μ.expect (fun x => (e x - m x)^4) ≤ D)
    (hf : μ.expect (fun x => (f x - n x)^4) ≤ D) :
    |μ.expect (fun x => e x*f x) - μ.expect (fun x => m x*n x)| ≤
      2*(U/u + u*(1+D)) := by
  have hs (g : α → ℝ) (h : μ.expect (fun x => (g x)^4) ≤ D) :
      μ.expect (fun x => (g x)^2) ≤ 1+D := by
    apply le_trans (μ.mono (g := fun x => 1+(g x)^4) (fun x => by
      nlinarith only [sq_nonneg ((g x)^2-1/2)]))
    rw [expect_add,expect_const]
    linarith
  rw [← expect_sub,show (fun x => e x*f x-m x*n x) =
      (fun x => m x*(f x-n x)+f x*(e x-m x)) by funext x; ring,expect_add,two_mul]
  apply le_trans (abs_add_le _ _)
  exact add_le_add ((μ.product_budget hu m _).trans
    (add_le_add (div_le_div_of_nonneg_right hm hu.le)
      (mul_le_mul_of_nonneg_left (hs _ hf) hu.le)))
    ((μ.product_budget hu f _).trans (add_le_add (div_le_div_of_nonneg_right hn hu.le)
      (mul_le_mul_of_nonneg_left (hs _ he) hu.le)))

theorem quad_transfer (μ : Law α) {P D : ℝ} {p : Triple} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (m e : α → Triple) (h : ∀ i j, |μ.expect (fun x => e x i*e x j) -
      μ.expect (fun x => m x i*m x j)| ≤ D) :
    |μ.expect (fun x => quad p (e x)) - μ.expect (fun x => quad p (m x))| ≤ 12*P*D := by
  have he (i j k : Fin 3) :
      |p i*μ.expect (fun x => e x j*e x k) - p i*μ.expect (fun x => m x j*m x k)| ≤ P*D := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp i).1]
    exact mul_le_mul (hp i).2 (h j k) (abs_nonneg _) ((hp i).1.trans (hp i).2)
  simp only [quad,expect_mul,expect_add,abs_le]
  have h₁ := abs_le.mp (he 0 1 2)
  have h₂ := abs_le.mp (he 1 2 0)
  have h₃ := abs_le.mp (he 2 0 1)
  constructor <;> linarith

theorem quad_second (μ : Law α) {P D : ℝ} {p : Triple} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (e : α → Triple) (h : ∀ i, μ.expect (fun x => (e x i)^4) ≤ D) :
    μ.expect (fun x => quad p (e x)^2) ≤ 144*P^2*D := by
  have h₁ (a b c : ℝ) : (-4*(a+b+c))^2 ≤ 48*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have h₂ (i : Fin 3) (a b : ℝ) : (p i*(a*b))^2 ≤ (P^2/2)*(a^4+b^4) := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i).1 (hp i).2 2)
      (sq_nonneg _))
    linarith only [mul_nonneg (sq_nonneg P) (sq_nonneg (a^2-b^2))]
  apply le_trans (μ.mono (g := fun x => 48*P^2*((e x 0)^4+(e x 1)^4+(e x 2)^4))
    (fun x => by
      unfold quad
      apply le_trans (h₁ _ _ _)
      linarith only [h₂ 0 (e x 1) (e x 2),h₂ 1 (e x 2) (e x 0),h₂ 2 (e x 0) (e x 1)]))
  rw [expect_mul,expect_add,expect_add]
  linarith only [mul_le_mul_of_nonneg_left (h 0) (sq_nonneg P),
    mul_le_mul_of_nonneg_left (h 1) (sq_nonneg P),mul_le_mul_of_nonneg_left (h 2) (sq_nonneg P)]

end Law
end BorderRank.Steering
