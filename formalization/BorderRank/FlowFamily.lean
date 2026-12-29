import BorderRank.FlowAlgebra
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset
def fan (I : Finset ℕ) (u : ℕ → Wave) := I.toList.foldr (fun i a => (u i).plus a) (Wave.C 0)
theorem fan_run (I : Finset ℕ) (u : ℕ → Wave) (n : ℕ) (t r : ℝ) :
    Wave.run n t r (fan I u) = ∑ i ∈ I, Wave.run n t r (u i) := by
  have h (a : List ℕ) : Wave.run n t r (a.foldr (fun i b => (u i).plus b) (Wave.C 0)) =
      (a.map fun i => Wave.run n t r (u i)).sum := by
    induction a <;> simp_all [Wave.run]
  unfold fan
  rw [h]
  simp

theorem fan_D (I : Finset ℕ) (u : ℕ → Wave) (n : ℕ) (r : ℝ) :
    (fan I u).D n r = ∑ i ∈ I, (u i).D n r := by
  have h (a : List ℕ) : (a.foldr (fun i b => (u i).plus b) (Wave.C 0)).D n r =
      (a.map fun i => (u i).D n r).sum := by
    induction a with
    | nil => cases n <;> simp [Wave.D_C]
    | cons i a e => simp [Wave.D_add,e]
  unfold fan
  rw [h]
  simp

/-- A list of future deadlines at one fixed time. -/
structure Family where
  I : Finset ℕ
  fee : ℕ → ℝ
  T : ℕ → ℝ
  pos : ∀ i ∈ I, 0 ≤ fee i
  time : ∀ i ∈ I, 1 ≤ T i
  budget : ∑ i ∈ I, fee i ≤ 1

namespace Family
variable (f : Family) {j k n i : ℕ} {r t : ℝ}
def x (i : ℕ) := max 0 (f.T i)⁻¹
theorem x0 (i) : 0 ≤ f.x i := le_max_left _ _
theorem posT (hi : i ∈ f.I) : 0 < f.T i := zero_lt_one.trans_le (f.time i hi)
theorem xeq (hi : i ∈ f.I) : f.x i = (f.T i)⁻¹ := max_eq_right (inv_pos.mpr (f.posT hi)).le
theorem xle (hi : i ∈ f.I) : f.x i ≤ 1 := by
  rw [f.xeq hi,inv_le_one₀ (f.posT hi)]
  exact f.time i hi

def mass (r : ℝ) (i : ℕ) := f.fee i*f.x i*exp (-f.x i*r)
theorem mp (r) (hi : i ∈ f.I) : 0 ≤ f.mass r i :=
  mul_nonneg (mul_nonneg (f.pos _ hi) (f.x0 i)) (exp_pos _).le

def M (n : ℕ) (r : ℝ) := ∑ i ∈ f.I, f.mass r i*f.x i^n
def W (n : ℕ) := fan f.I fun i =>
  (Wave.atom (f.x i) (f.x0 i)).scale (f.fee i*f.x i*f.x i^n)

theorem nonneg (n r) : 0 ≤ f.M n r :=
  sum_nonneg fun i e => mul_nonneg (f.mp r e) (pow_nonneg (f.x0 i) n)

theorem total (hr : 0 ≤ r) : f.M 0 r ≤ 1 := by
  apply le_trans _ f.budget
  refine sum_le_sum fun i hi => ?_
  rw [pow_zero,mul_one,mass]
  have h := f.pos i hi
  refine (mul_le_of_le_one_right (mul_nonneg h (f.x0 i)) (exp_le_one_iff.mpr ?_)).trans
    (mul_le_of_le_one_right h (f.xle hi))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (f.x0 i)) hr

theorem mono (h : j ≤ k) (r) : f.M k r ≤ f.M j r := by
  apply sum_le_sum
  exact fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (f.x0 _) (f.xle hi) h) (f.mp _ hi)

theorem corr (j k : ℕ) (r : ℝ) : f.M j r*f.M k r ≤ f.M 0 r*f.M (j+k) r := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a^j*b^k + b^j*a^k ≤ a^(j+k)+b^(j+k) := by
    rw [pow_add,pow_add]
    rcases le_total a b with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha h j))
        (sub_nonneg.mpr (pow_le_pow_left₀ ha h k))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h j))
      (sub_nonneg.mpr (pow_le_pow_left₀ hb h k))]
  have p : f.M j r*f.M k r + f.M k r*f.M j r ≤ f.M 0 r*f.M (j+k) r+f.M (j+k) r*f.M 0 r := by
    unfold M
    simp only [sum_mul_sum,← sum_add_distrib,pow_zero,mul_one]
    exact sum_le_sum fun i hi => sum_le_sum fun l hl => by
      linarith only [mul_le_mul_of_nonneg_right
        (aux (f.x i) (f.x l) (f.x0 _) (f.x0 _)) (mul_nonneg (f.mp r hi) (f.mp r hl))]
  linarith

theorem WD (j n : ℕ) (r) : (f.W j).D n r = (-1:ℝ)^n * f.M (j+n) r := by
  unfold W M
  rw [fan_D,mul_sum]
  refine sum_congr rfl fun i h => ?_
  rw [Wave.D_scale,Wave.D_atom,mass,pow_add,neg_eq_neg_one_mul (f.x i),mul_pow]
  ring

theorem WA (n : ℕ) (r) : Wave.at0 r (f.W n) = f.M n r := by
  simpa using f.WD n 0 r

theorem Wrun (n : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    Wave.run (n+1) t r (f.W n) =
    ∑ i ∈ f.I, f.fee i * Heat.G (f.T i + t) r * ((f.T i + t)⁻¹)^n := by
  unfold W
  rw [fan_run]
  refine sum_congr rfl fun i hi => ?_
  have p := f.posT hi
  simp only [Wave.run,Wave.ray,Heat.G,f.xeq hi]
  rw [show 1+t*(f.T i)⁻¹ = (f.T i+t)/f.T i by field_simp,
      show -(f.T i)⁻¹*r/((f.T i+t)/f.T i) = -r/(f.T i+t) by field_simp,
      pow_succ,div_pow,inv_pow,inv_pow]
  field_simp

end Family
end BorderRank.Tripod.Capped.Rect.HeatFlow
