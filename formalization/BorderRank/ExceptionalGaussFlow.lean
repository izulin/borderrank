import BorderRank.ExceptionalGaussian

/-! # Positive two-dimensional heat averages and the semigroup law -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
abbrev Pt := ℝ × ℝ
abbrev Fn := Pt → ℝ
variable {s t : ℝ} {f g : Fn}

def G (t : ℝ) (m x : Pt) := bell t m.1 x.1 * bell t m.2 x.2
def H (t : ℝ) (m : Pt) (f : Fn) := ∫ x, G t m x * f x
def mix (s t p q : ℝ) := (t*p+s*q)/(s+t)
def join (s t : ℝ) (p q : Pt) : Pt := (mix s t p.1 q.1,mix s t p.2 q.2)
def time (s t : ℝ) := s*t/(s+t)

theorem time_pos (hs : 0 < s) (ht : 0 < t) : 0 < time s t := by unfold time;positivity

theorem bell_product (hs : 0 < s) (ht : 0 < t) (p q x : ℝ) :
    bell s p x * bell t q x = bell (s+t) p q * bell (time s t) (mix s t p q) x := by
  have e : √(s+t)*√(time s t) = √s*√t := by
    rw [← sqrt_mul (by positivity),← sqrt_mul hs.le,time,mul_div_cancel₀ _ (by positivity)]
  have e' : -(x-p)^2/(2*s) + -(x-q)^2/(2*t) =
      -(q-p)^2/(2*(s+t)) + -(x-mix s t p q)^2/(2*time s t) := by
    unfold mix time
    field_simp
    ring
  unfold bell base
  rw [div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add,e',mul_mul_mul_comm (√s),
    mul_mul_mul_comm (√(s+t)),e]

theorem G_product (hs : 0 < s) (ht : 0 < t) (p q x : Pt) :
    G s p x * G t q x = G (s+t) p q * G (time s t) (join s t p q) x := by
  unfold G join
  rw [mul_mul_mul_comm,bell_product hs ht,bell_product hs ht]
  ring

theorem G_symm (t : ℝ) (p x : Pt) : G t p x = G t x p := by
  unfold G bell base
  rw [sub_sq_comm x.1,sub_sq_comm x.2]

theorem G_cont (t : ℝ) : Continuous (fun z : Pt × Pt => G t z.1 z.2) := by
  unfold G bell base;fun_prop

theorem G_pos (ht : 0 < t) (m x : Pt) : 0 < G t m x :=
  mul_pos (bell_pos ht ..) (bell_pos ht ..)

theorem G_int (ht : 0 < t) (m : Pt) : Integrable (G t m) :=
  (bell_int ht m.1).mul_prod (bell_int ht m.2)

theorem G_one (ht : 0 < t) (m : Pt) : ∫ x, G t m x = 1 := by
  exact (integral_prod_mul (μ:=volume) (ν:=volume) (bell t m.1) (bell t m.2)).trans
    (by rw [bell_integral ht,bell_integral ht,one_mul])

def Nice (f : Fn) := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem Nice.int (h : Nice f) (ht : 0 < t) (p : Pt) :
    Integrable (fun x => G t p x*f x) := by
  obtain ⟨c,e⟩ := h.2
  exact (G_int ht p).mul_bdd h.1.aestronglyMeasurable
    (ae_of_all _ fun x => show ‖f x‖ ≤ c by rw [norm_eq_abs]; exact e x)

theorem Nice.const (c : ℝ) : Nice (fun _ => c) := ⟨continuous_const,|c|,fun _ => le_rfl⟩

theorem Nice.plus (h : Nice f) (u : Nice g) : Nice (fun x => f x+g x) := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := u.2
  exact ⟨h.1.add u.1,a+b,fun x => (abs_add_le ..).trans (add_le_add (ha _) (hb _))⟩

theorem Nice.times (h : Nice f) (u : Nice g) : Nice (fun x => f x*g x) := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := u.2
  refine ⟨h.1.mul u.1,a*b,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha x))

theorem Nice.sub (h : Nice f) (u : Nice g) : Nice (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus ((Nice.const (-1)).times u)

theorem Nice.sum {ι : Type*} (S : Finset ι) (u : ι → Fn)
    (h : ∀ i ∈ S, Nice (u i)) : Nice (fun x => ∑ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Nice.const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Nice.inverse {c : ℝ} (h : Nice f) (hc : 0 < c) (e : ∀ x, c ≤ f x) :
    Nice (fun x => (f x)⁻¹) := by
  refine ⟨h.1.inv₀ (fun x => (hc.trans_le (e x)).ne'),c⁻¹,fun x => ?_⟩
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le (e x)))]
  exact one_div_le_one_div_of_le hc (e x) |>.trans_eq (by rw [one_div]) |>.trans'
    (by rw [one_div])

theorem Nice.log {c : ℝ} (h : Nice f) (hc : 0 < c) (e : ∀ x, c ≤ f x) :
    Nice (fun x => Real.log (f x)) := by
  obtain ⟨b,hb⟩ := h.2
  refine ⟨h.1.log (fun x => (hc.trans_le (e x)).ne'),|Real.log c|+|Real.log b|,fun x => ?_⟩
  rw [abs_le]
  have lo := Real.log_le_log hc (e x)
  have hi := Real.log_le_log (hc.trans_le (e x)) ((le_abs_self _).trans (hb x))
  constructor <;> linarith only [lo,hi,le_abs_self (Real.log b),neg_le_abs (Real.log c),
    abs_nonneg (Real.log b),abs_nonneg (Real.log c)]

theorem Nice.gauss (ht : 0 < t) (p : Pt) : Nice (G t p) := by
  have e := norming_pos
  have b (x m : ℝ) : bell t m x ≤ 1/(√t*norming) :=
    div_le_div_of_nonneg_right (base_one ht _) (by positivity)
  refine ⟨by unfold G bell base; fun_prop,1/(√t*norming)*(1/(√t*norming)),?_⟩
  intro x
  rw [abs_of_pos (G_pos ht ..)]
  exact mul_le_mul (b ..) (b ..) (bell_pos ht ..).le (by positivity)

theorem H_const (ht : 0 < t) (p : Pt) (c : ℝ) : H t p (fun _ => c) = c := by
  rw [H,integral_mul_const,G_one ht,one_mul]

theorem H_smul (t : ℝ) (p : Pt) (c : ℝ) (f : Fn) :
    H t p (fun x => c*f x) = c*H t p f := by
  simp only [H,mul_left_comm _ c,integral_const_mul]

theorem H_add (ht : 0 < t) (p : Pt) (a : Nice f) (b : Nice g) :
    H t p (fun x => f x+g x) = H t p f+H t p g := by
  simp only [H,mul_add,integral_add (a.int ht p) (b.int ht p)]

theorem H_sum {ι : Type*} (ht : 0 < t) (p : Pt) (S : Finset ι) (u : ι → Fn)
    (h : ∀ i ∈ S, Nice (u i)) :
    H t p (fun x => ∑ i ∈ S, u i x) = ∑ i ∈ S, H t p (u i) := by
  simp only [H,mul_sum]
  exact integral_finsetSum S fun i hi => (h i hi).int ht _

theorem H_mono (ht : 0 < t) (p : Pt) (a : Nice f) (b : Nice g) (le : ∀ x, f x ≤ g x) :
    H t p f ≤ H t p g :=
  integral_mono (a.int ht p) (b.int ht p)
    (fun x => mul_le_mul_of_nonneg_left (le x) (G_pos ht ..).le)

theorem H_G (hs : 0 < s) (ht : 0 < t) (p q : Pt) :
    H s p (G t q) = G (s+t) p q := by
  unfold H
  simp_rw [G_product hs ht,integral_const_mul,G_one (time_pos hs ht),mul_one]


theorem weight_int (hs : 0 < s) (ht : 0 < t) (p : Pt) :
    Integrable (fun z : Pt × Pt => G s p z.1 * G t z.1 z.2) := by
  apply (integrable_prod_iff (by unfold G bell base; fun_prop)).mpr
  constructor
  · exact ae_of_all _ (fun x => (G_int ht x).const_mul (G s p x))
  have e (x y : Pt) : ‖G s p x * G t x y‖ = G s p x * G t x y := by
    rw [norm_eq_abs,abs_of_pos (mul_pos (G_pos hs ..) (G_pos ht ..))]
  simp only [e,integral_const_mul,G_one ht,mul_one]
  exact G_int hs p

theorem H_H (hs : 0 < s) (ht : 0 < t) (p : Pt) (h : Nice f) :
    H s p (fun x => H t x f) = H (s+t) p f := by
  obtain ⟨C,hC⟩ := h.2
  have it : Integrable (Function.uncurry (fun x y : Pt => G s p x * G t x y * f y)) := by
    exact (weight_int hs ht p).mul_bdd (h.1.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => show ‖f z.2‖ ≤ C by rw [norm_eq_abs];exact hC _)
  have e := integral_integral_swap it
  have a (x : Pt) : ∫ y, G s p x*G t x y*f y = G s p x * H t x f := by
    simp_rw [mul_assoc,integral_const_mul,H]
  have b (y : Pt) : ∫ x, G s p x*G t x y*f y = G (s+t) p y*f y := by
    rw [integral_mul_const]
    simp_rw [G_symm t _ y]
    exact congrArg (· * f y) (H_G hs ht p y)
  simp_rw [a,b] at e
  exact e

theorem H_nonneg (ht : 0 < t) (p : Pt) (h : ∀ x, 0 ≤ f x) : 0 ≤ H t p f :=
  integral_nonneg (fun x => mul_nonneg (G_pos ht p x).le (h x))

end BorderRank.Exceptional.Gauss
