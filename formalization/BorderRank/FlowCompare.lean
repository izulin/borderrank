import BorderRank.FlowSource
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset
namespace Family
variable (f : Family) {r t : ℝ}

def solution (n j : ℕ) (t r : ℝ) :=
  Wave.run (j+3) t r ((f.source n).ds j)

theorem bound (n j : ℕ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    |f.solution n j t r| ≤ fac j * ∑ i ∈ f.I,
      f.fee i*Heat.G (f.T i+t) r*((f.T i+t)⁻¹)^(2+j) := by
  have e := f.Wrun (2+j) ht r
  rw [show 2+j+1=j+3 by omega] at e
  rw [← e]
  have a {x : ℝ} := f.derivative (r:=x) n j
  let X := (f.W (2+j)).scale (fac j)
  let Y := (f.source n).ds j
  have u : Wave.run (j+3) t r Y ≤ Wave.run (j+3) t r X := by
    apply Wave.mono _ _ _ ht hr
    intro x hx
    dsimp only [X]
    rw [Wave.at_scale,f.WA]
    exact (abs_le.mp (a hx)).2
  have l : Wave.run (j+3) t r (Y.scale (-1)) ≤ Wave.run (j+3) t r X := by
    apply Wave.mono _ _ _ ht hr
    intro x hx
    dsimp only [X]
    rw [Wave.at_scale,Wave.at_scale,f.WA,neg_one_mul,neg_le]
    exact (abs_le.mp (a hx)).1
  rw [abs_le]
  refine ⟨?_,u⟩
  rw [Wave.run,neg_one_mul,neg_le] at l
  exact l

theorem spatial (n j : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    HasDerivAt (f.solution n j t) (f.solution n (j+1) t r) r :=
  ((f.source n).ds j).spatial (j+3) ht r

theorem temporal (n j : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    HasDerivAt (fun s => f.solution n j s r)
      (((j:ℝ)+3)*f.solution n (j+1) t r+r*f.solution n (j+2) t r) t := by
  have e := ((f.source n).ds j).temporal (j+3) ht r
  push_cast at e
  exact e

theorem step (r : ℝ) (n : ℕ) : Wave.at0 r (f.source (n+1)) =
    (f.M 1 r)^2+(1-f.M 0 r)*Wave.at0 r (f.source n) := by
  rw [source,Wave.at_plus,Wave.at_prod,Wave.at_prod,Wave.at_sub,Wave.atC,WA,WA,sq]

theorem start (r : ℝ) (n : ℕ) :
    f.solution n 0 0 r = Wave.at0 r (f.source n) := by rw [solution,Wave.start];rfl

theorem geometric (n : ℕ) (hr : 0 ≤ r) : |f.M 0 r * Wave.at0 r (f.source n) - f.M 1 r ^2| ≤
    f.M 1 r ^2*(1-f.M 0 r)^n := by
  induction n with
  | zero => simp [source,abs_of_nonneg (sq_nonneg (f.M 1 r))]
  | succ n ih =>
    rw [step,show f.M 0 r*(f.M 1 r ^2 + (1-f.M 0 r)*Wave.at0 r (f.source n)) - f.M 1 r ^2 =
       (f.M 0 r*Wave.at0 r (f.source n)-f.M 1 r ^2)*(1-f.M 0 r) by ring,
       abs_mul,abs_of_nonneg (sub_nonneg.mpr (f.total hr)),pow_succ (1-f.M 0 r) n,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (f.total hr))

theorem accurate (n : ℕ) (hr : 0 ≤ r) (h0 : 0 < f.M 0 r) :
    |f.solution n 0 0 r - f.M 1 r ^2 / f.M 0 r| ≤ 1/(n+1:ℝ) := by
  have e : (n+1:ℝ)*(1-f.M 0 r)^n * f.M 0 r ≤ 1 := by
    have ge : (n+1:ℝ)*(1-f.M 0 r)^n ≤ ∑ k ∈ range (n+1), (1-f.M 0 r)^k := by
      simpa using sum_le_sum (s:=range (n+1)) (f:=fun _ => (1-f.M 0 r)^n)
        (g:=fun k => (1-f.M 0 r)^k) (fun k hk => pow_le_pow_of_le_one
          (sub_nonneg.mpr (f.total hr)) (by linarith) (Nat.le_of_lt_succ (mem_range.mp hk)))
    have u := geom_sum_mul (1-f.M 0 r) (n+1)
    linarith only [u,pow_nonneg (sub_nonneg.mpr (f.total hr)) (n+1),
      mul_le_mul_of_nonneg_right ge h0.le]
  rw [start,← mul_div_cancel_left₀ (Wave.at0 r (f.source n)) h0.ne',
    ← sub_div,abs_div,abs_of_pos h0]
  apply (div_le_div_of_nonneg_right (f.geometric n hr) h0.le).trans
  rw [div_le_div_iff₀ h0 (by positivity)]
  have m := pow_le_pow_left₀ (f.nonneg 1 r) (f.mono (show 0 ≤ 1 by decide) r) 2
  linarith only [mul_le_mul_of_nonneg_right m
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr (f.total hr)) n)
        (show 0 ≤ (n:ℝ)+1 by positivity)),mul_le_mul_of_nonneg_right e h0.le]

end Family
end BorderRank.Tripod.Capped.Rect.HeatFlow
