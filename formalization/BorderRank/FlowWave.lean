import BorderRank.FlowPositive
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
/-- Finite linear combinations of decaying exponentials. Evolving a
radial Gaussian for heat time t maps its rate x to x/(1+t*x). -/
inductive Wave where
  | atom (x : ℝ) (h : 0 ≤ x)
  | plus (u v : Wave)
  | scale (a : ℝ) (u : Wave)

namespace Wave
variable {m j : ℕ} {t r x : ℝ}
def ray (x : ℝ) (m : ℕ) (t r : ℝ) :=
  exp (-x*r/(1+t*x))/(1+t*x)^m

def run (m : ℕ) (t r : ℝ) : Wave → ℝ
  | .atom x _ => ray x m t r
  | .plus u v => run m t r u + run m t r v
  | .scale a u => a*run m t r u

def slope : Wave → Wave
  | .atom x h => .scale (-x) (.atom x h)
  | .plus u v => .plus u.slope v.slope
  | .scale a u => .scale a u.slope

def norm : Wave → ℝ
  | .atom _ _ => 1
  | .plus u v => u.norm+v.norm
  | .scale a u => |a| * u.norm

def sub (u v : Wave) := u.plus (v.scale (-1))
@[simp] theorem run_sub (m) (t r : ℝ) (u v : Wave) :
    run m t r (u.sub v) = run m t r u - run m t r v := by simp [sub,run,sub_eq_add_neg]

def at0 (r : ℝ) := run 0 0 r
theorem start (u : Wave) (m : ℕ) (r : ℝ) : run m 0 r u = at0 r u := by
  unfold at0
  induction u <;> simp_all [run,ray]

theorem bound (u : Wave) (m) (ht : 0 ≤ t) (hr : 0 ≤ r) : |run m t r u| ≤ u.norm := by
  induction u with
  | plus u v a b => exact (abs_add_le _ _).trans (add_le_add a b)
  | scale c u a =>
    rw [run,norm,abs_mul]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  | atom x h =>
    simp only [run,norm,ray]
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr) (by positivity))).trans
        (one_le_pow₀ (by linarith [mul_nonneg ht h]))

theorem cont (u : Wave) (m) (ht : 0 ≤ t) (r : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => run m p.1 p.2 u) (t,r) := by
  induction u with
  | plus _ _ a b => exact a.add b
  | scale c _ a => exact continuousAt_const.mul a
  | atom x h =>
    simp only [run,ray]
    fun_prop (disch := simp only; positivity)

theorem spatial (u : Wave) (m : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    HasDerivAt (fun z => run m t z u) (run (m+1) t r (slope u)) r := by
  induction u with
  | plus _ _ a b => exact a.add b
  | scale c _ a => exact a.const_mul c
  | atom x h =>
    simp only [slope,run,ray]
    convert ((((hasDerivAt_id' r).const_mul (-x)).div_const (1+t*x)).exp.div_const
      ((1+t*x)^m)) using 1
    rw [pow_succ]
    field_simp

theorem temporal (u : Wave) (m : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    HasDerivAt (fun z => run m z r u)
      (m*run (m+1) t r u.slope + r*run (m+2) t r u.slope.slope) t := by
  induction u with
  | plus _ _ a b =>
    convert a.add b using 1
    · rfl
    simp only [Wave.slope,run]
    ring
  | scale c _ a =>
    simp only [Wave.slope,run]
    convert a.const_mul c using 1
    ring
  | atom x h =>
    simp only [slope,run,ray]
    have e := ((hasDerivAt_id' t).mul_const x).const_add 1
    have d := ((hasDerivAt_const t (-x*r)).div e (by dsimp;positivity)).exp
    convert d.div (e.fun_pow m) (by dsimp;positivity) using 1
    simp only [Pi.div_apply,one_mul,zero_mul,zero_sub,neg_mul,neg_neg]
    cases m with
    | zero => simp;ring
    | succ m =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      field_simp
      ring

theorem positive (u : Wave) (m : ℕ) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ at0 x u) : 0 ≤ run m t r u := by
  apply maximum (m:=m) (M:=u.norm) (P:=fun t r => run m t r u)
    (Q:=fun t r => run (m+1) t r u.slope)
    (R:=fun t r => run (m+2) t r u.slope.slope) (by positivity) ht
    (fun _ _ h _ => u.cont m h _) (fun _ _ h _ => u.spatial m h _)
    (fun _ _ h _ => u.slope.spatial (m+1) h _) (fun _ _ h _ => u.temporal m h _)
    (fun _ _ ht hr => (abs_le.mp (u.bound _ ht hr)).1) _ _ hr
  simpa only [start] using h

theorem mono (u v : Wave) (m : ℕ) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ x : ℝ, 0 ≤ x → at0 x u ≤ at0 x v) : run m t r u ≤ run m t r v := by
  simpa using (v.sub u).positive m ht hr (by
    intro x hx;simpa [at0] using sub_nonneg.mpr (h x hx))

end Wave
end BorderRank.Tripod.Capped.Rect.HeatFlow
