import BorderRank.FlowFamily
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset
namespace Family
variable (f : Family) {r : ℝ}

def source (f : Family) : ℕ → Wave
  | 0 => Wave.C 0
  | N+1 => ((f.W 1).prod (f.W 1)).plus (((Wave.C 1).sub (f.W 0)).prod (f.source N))

def fac (l : ℕ) : ℝ := 2^(l*(l+2))
theorem fac_pos (l : ℕ) : 0 < fac l := by unfold fac;positivity

theorem fac_step {j l : ℕ} (h : j < l) : (2:ℝ)^l * (1 + fac j) ≤ fac l := by
  have e : 1 ≤ fac j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_left (show 1+fac j ≤ 2*fac j by linarith)
    (show 0 ≤ (2:ℝ)^l by positivity)).trans ?_
  unfold fac
  rw [← mul_assoc,← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem choose_total (l : ℕ) : (∑ i ∈ range (l+1), (l.choose i:ℝ)) = 2^l := by
  have h := add_pow (1:ℝ) 1 l
  norm_num at h
  exact h.symm

theorem core (l : ℕ) (r : ℝ) :
    |((f.W 1).prod (f.W 1)).D l r| ≤ 2^l * (f.M 0 r*f.M (2+l) r) := by
  rw [Wave.D_prod,← choose_total,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (l.choose i:ℝ)),WD,WD,abs_mul,
    abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_pow,one_mul,one_mul,
    abs_of_nonneg (f.nonneg _ _),abs_of_nonneg (f.nonneg _ _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (2+l) = (1+i)+(1+(l-i)) by omega]
  apply corr

theorem derivative (n l : ℕ) (hr : 0 ≤ r) :
    |(f.source n).D l r| ≤ fac l * f.M (2+l) r := by
  induction n generalizing l with
  | zero =>
    have h := mul_nonneg (fac_pos l).le (f.nonneg (2+l) r)
    cases l <;> simp only [source, Wave.D0, Wave.atC,Wave.D_C,abs_zero] <;> exact h
  | succ n ih =>
    rw [source,Wave.D_add,Wave.D_prod _ (f.source n),sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,Wave.D0,Wave.at_sub,
      Wave.atC,WA]
    have a := mul_nonneg (f.nonneg 0 r) (f.nonneg (2+l) r)
    have b := abs_add_le (∑ x ∈ range l, (l.choose (x+1):ℝ) *
        ((Wave.C 1).sub (f.W 0)).D (x+1) r * (f.source n).D (l-(x+1)) r)
        ((1-f.M 0 r) * (f.source n).D l r)
    rw [abs_mul (1-_),abs_of_nonneg (sub_nonneg.mpr (f.total hr))] at b
    apply (abs_add_le _ _).trans
    apply (add_le_add (f.core l r) b).trans
    have t := mul_le_mul_of_nonneg_left (ih l) (sub_nonneg.mpr (f.total hr))
    cases l with
    | zero => simp only [range_zero,sum_empty,abs_zero,pow_zero]
              unfold fac at *
              norm_num at *
              linarith only [t]
    | succ k =>
      let C := fac k * (f.M 0 r*f.M (2+(k+1)) r)
      have w : (∑ x ∈ range (k+1), |((k+1).choose (x+1):ℝ) *
          ((Wave.C 1).sub (f.W 0)).D (x+1) r * (f.source n).D (k+1-(x+1)) r|) ≤
          (∑ x ∈ range (k+1), ((k+1).choose (x+1):ℝ))*C := by
        rw [sum_mul]
        refine sum_le_sum fun x hx => ?_
        have le := mem_range.mp hx
        let j := k+1-(x+1)
        have lt : j ≤ k := by omega
        have lj : fac j ≤ fac k := pow_le_pow_right₀ (by norm_num) (by nlinarith)
        rw [Wave.D_sub,Wave.D_C,zero_sub,abs_mul,abs_mul,abs_neg,WD,abs_mul,
          abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (f.nonneg _ _),
          abs_of_nonneg (by positivity : 0 ≤ ((k+1).choose (x+1):ℝ)),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (mul_le_mul_of_nonneg_left (ih _) (f.nonneg _ _)).trans ?_
        have p := f.corr (0+(x+1)) (2+j) r
        rw [show 0+(x+1)+(2+j) = 2+(k+1) by omega] at p
        rw [mul_left_comm]
        exact mul_le_mul lj p (mul_nonneg (f.nonneg _ _) (f.nonneg _ _)) (fac_pos _).le
      have u := choose_total (k+1)
      rw [sum_range_succ',Nat.choose_zero_right,Nat.cast_one] at u
      have v := (abs_sum_le_sum_abs _ _).trans w
      have y := mul_le_mul_of_nonneg_right (fac_step (show k<k+1 by omega)) a
      unfold C at v
      linarith only [v,t,y,mul_nonneg (fac_pos k).le a,
        congrArg (fun t => t * (fac k*(f.M 0 r*f.M (2+(k+1)) r))) u]

end Family
end BorderRank.Tripod.Capped.Rect.HeatFlow
