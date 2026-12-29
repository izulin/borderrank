import BorderRank.HeatGame
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
/-- Write the squared radius as q^6400. Integer exponents keep all
error estimates uniform over the mesh, the deadlines and the field. -/
structure Scale where
  q : ℝ
  large : 10^40 ≤ q

namespace Scale
variable (s : Scale)
theorem big : 100 ≤ s.q := le_trans (by norm_num) s.large
theorem pos : 0 < s.q := by linarith [s.big]
theorem one : 1 ≤ s.q := by linarith [s.big]
def p (i : ℤ) := s.q ^ i
theorem pp (i : ℤ) : 0 < s.p i := zpow_pos s.pos _
theorem product (i j : ℤ) : s.p i * s.p j = s.p (i+j) :=
  (zpow_add₀ s.pos.ne' i j).symm
@[simp] theorem zero : s.p 0 = 1 := zpow_zero s.q
@[simp] theorem first : s.p 1 = s.q := zpow_one s.q
theorem mono {i j : ℤ} (h : i ≤ j) : s.p i ≤ s.p j := zpow_le_zpow_right₀ s.one h
theorem grow (i : ℤ) : 10^40*s.p i ≤ s.p (i+1) := by
  rw [← product,first,mul_comm]
  exact mul_le_mul_of_nonneg_left s.large (s.pp _).le
theorem tiny {i : ℤ} (h : i ≤ -1) : s.p i ≤ 1/10^40 := by
  have h' := s.grow i
  have ht := s.mono (show i+1 ≤ 0 by omega)
  rw [s.zero] at ht
  linarith
theorem splits (i j : ℤ) : s.p i = s.p (i-j)*s.p j := by
  rw [s.product,sub_add_cancel]

def B (v : ℝ) (i : ℤ) (x : ℝ) : Prop := |x| ≤ s.p i * v
abbrev O (i : ℤ) (x : ℝ) : Prop := s.B 1 i x
variable {s} {i j k : ℤ} {v u x y : ℝ}

namespace B
theorem le (h : s.B v i x) : |x| ≤ s.p i*v := h
theorem abs (h : s.O i x) : |x| ≤ s.p i := by simpa using h.le
theorem nonneg (h : s.B v i x) : 0 ≤ v :=
  nonneg_of_mul_nonneg_right ((abs_nonneg x).trans h.le) (s.pp i)
theorem of_abs (h : |x| ≤ s.p i) : s.O i x := by simpa [O,B] using h
theorem of_pos (hx : 0 ≤ x) (h : x ≤ s.p i) : s.O i x :=
  of_abs ((abs_of_nonneg hx).trans_le h)
theorem up (h : s.B v i x) (e : i ≤ j := by decide) : s.B v j x :=
  h.le.trans (mul_le_mul_of_nonneg_right (s.mono e) h.nonneg)
theorem eq (h : s.B v i x) (e : y = x) : s.B v i y := e.symm ▸ h
theorem dom (h : s.B v i x) (e : |y| ≤ |x|) : s.B v i y := e.trans h.le
theorem neg (h : s.B v i x) : s.B v i (-x) := by simpa [B] using h.le
theorem add (h : s.B v i x) (a : s.B v j y)
    (b : i < k := by decide) (c : j < k := by decide) : s.B v k (x+y) := by
  have l := (s.grow i).trans (s.mono (show i+1 ≤ k by omega))
  have r := (s.grow j).trans (s.mono (show j+1 ≤ k by omega))
  refine (abs_add_le _ _).trans ((add_le_add h.le a.le).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [s.pp i,s.pp j]) h.nonneg
theorem sub (h : s.B v i x) (a : s.B v j y)
    (b : i < k := by decide) (c : j < k := by decide) : s.B v k (x-y) := by
  rw [sub_eq_add_neg];exact h.add a.neg b c
theorem sum (h : s.B v i x) (a : s.B v j y) : s.B v (max i j+1) (x+y) :=
  h.add a (by omega) (by omega)
theorem diff (h : s.B v i x) (a : s.B v j y) : s.B v (max i j+1) (x-y) :=
  h.sub a (by omega) (by omega)
theorem mul (h : s.B v i x) (a : s.B u j y) : s.B (v*u) (i+j) (x*y) := by
  unfold B; rw [abs_mul,← s.product,mul_mul_mul_comm]
  exact mul_le_mul h.le a.le (abs_nonneg _) ((abs_nonneg x).trans h.le)
theorem left (h : s.O i x) (a : s.B u j y) : s.B u (i+j) (x*y) := by
  simpa only [one_mul] using h.mul a
theorem right (h : s.B v i x) (a : s.O j y) : s.B v (i+j) (x*y) := by
  simpa only [mul_one] using h.mul a
theorem sq (h : s.O i x) : s.O (i+i) (x^2) := by rw [pow_two];exact h.left h
theorem scalar (c : ℝ) (hc : |c| ≤ 10^40 := by norm_num) : s.O 1 c :=
  of_abs (by rw [first];exact hc.trans s.large)
theorem self (hv : 0 ≤ v) : s.B v 0 v := by simp [B,abs_of_nonneg hv]
theorem pwr (s : Scale) (k : ℤ) : s.O k (s.p k) := of_pos (s.pp _).le le_rfl
theorem erase (h : s.B v i x) (a : s.O j v) : s.O (i+j) x :=
  of_abs (h.le.trans (by rw [← product]
                         exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans a.abs) (s.pp _).le))
theorem short (h : s.O i x) (hi : i ≤ -1 := by decide) : |x| ≤ 1/10^40 :=
  h.abs.trans (s.tiny hi)
end B
end Scale
end BorderRank.Tripod.Capped.Heat
