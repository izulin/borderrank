import BorderRank.TripodAmplify
import BorderRank.DensityFixed

/-! # The rectangular exponent from the finite upper bound

Choose one dyadic block large enough to absorb its square-root overhead
into the slack in the exponent. Apply interpolation to its tensor powers.
The dimension that controls the cost of interpolation is now fixed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Tripod
open Real Filter Exceptional
universe u

namespace Blocks
variable {a b c x y z w : ℝ}

theorem shape (px : 0 < x) (py : 0 < y) (pz : 0 < z) (eq : x+y+z=1) (pw : 0 < w) :
    Interior (w*(1-x)*(1-z)) (w*(1-x)*(1-y)) (w*(1-y)*(1-z)) ∧
      curve (w*(1-x)*(1-z)) (w*(1-x)*(1-y)) (w*(1-y)*(1-z)) = w := by
  have ux : 0 < 1-x := by linarith
  have uy : 0 < 1-y := by linarith
  have uz : 0 < 1-z := by linarith
  let U := w*(1-x)*(1-y)*(1-z)
  have hU : 0 < U := by dsimp [U];positivity
  constructor
  · refine ⟨by positivity,by positivity,by positivity,?_,?_,?_⟩
    · have e : 0 < w*U*(1-x+(1-z)-(1-y)) := by
        exact mul_pos (by positivity) (by linarith)
      unfold U at e
      linarith only [e]
    · have e : 0 < w*U*(1-x+(1-y)-(1-z)) := by
        exact mul_pos (by positivity) (by linarith)
      unfold U at e
      linarith only [e]
    have e : 0 < w*U*(1-y+(1-z)-(1-x)) := by
      exact mul_pos (by positivity) (by linarith)
    unfold U at e
    linarith only [e]
  unfold curve
  have d : w*(1-x)*(1-z)*(w*(1-x)*(1-y))+w*(1-x)*(1-z)*(w*(1-y)*(1-z))+
      w*(1-x)*(1-y)*(w*(1-y)*(1-z)) = 2*w*U := by
    rw [show 2*w*U = ((1-x)+(1-y)+(1-z))*w*U by rw [show (1-x)+(1-y)+(1-z)=2 by linarith]]
    unfold U
    ring
  rw [d,div_eq_iff (by positivity)]
  unfold U
  ring

theorem absorb (C D η : ℝ) (hd : 0 ≤ D) (hp : 0 < η) :
    ∀ᶠ t : ℕ in atTop, C+D*log ((t:ℝ)+2) ≤ η*t := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((2*C+2*η+(2*D)^2/η)/η))] with t ht
  have h := (div_le_iff₀ hp).mp ht
  have e := log_le_sub_one_of_pos (show 0 < √((t:ℝ)+2) by positivity)
  rw [log_sqrt (by positivity)] at e
  have f : 4*D*√((t:ℝ)+2) ≤ η*((t:ℝ)+2)+(2*D)^2/η := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    linarith only [sq_nonneg (η*√((t:ℝ)+2)-2*D),
      congrArg (fun r => η^2*r) (sq_sqrt (show 0 ≤ (t:ℝ)+2 by positivity))]
  linarith only [h,f,mul_le_mul_of_nonneg_left e hd,hd]

def size (t : ℕ) (a : ℝ) := ⌈bits (t*a)⌉₊

theorem size_cast (t : ℕ) (a : ℝ) : size t a = ⌈(((2^t:ℕ):ℝ)^a)⌉₊ := by
  simp only [size,bits,Nat.cast_pow,Nat.cast_ofNat,rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem block_bound (K : Type u) [Field K] [Infinite K]
    (h : Interior a b c) (le : curve a b c < w) :
    ∃ t : ℕ, 0 < t ∧ (br (mm K (size t a) (size t b) (size t c)):ℝ) ≤ bits (t*w) := by
  obtain ⟨C,hC,upper⟩ := fixed_upper.{u} h
  have pl : 0 < log 2 := log_pos (by norm_num)
  have hg := absorb (log C) (1/2) ((w-curve a b c)*log 2) (by norm_num) (by positivity)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually (upper (K:=K))
  obtain ⟨t,pg,est,hη⟩ := ((eventually_gt_atTop 0).and (ht.and hg)).exists
  refine ⟨t,pg,?_⟩
  rw [size_cast,size_cast,size_cast]
  refine est.trans ?_
  push_cast
  rw [log_pow]
  apply (log_le_log_iff (by positivity) (bits_pos _)).mp
  rw [log_mul (by positivity) (by positivity),log_mul hC.ne' (by positivity),
    log_sqrt (by positivity),log_rpow (by positivity),log_pow,bits,log_rpow (by positivity)]
  have u := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have v := log_le_log (show 0 < (t:ℝ)*log 2 by positivity)
    (show (t:ℝ)*log 2 ≤ (t:ℝ)+2 by nlinarith)
  linarith only [hη,v]

theorem covered (m : ℕ) {t : ℕ} (ht : 0 < t) (ha : 0 < a) :
    rounded m a ≤ size t a ^ (m / t + 1) := by
  have le : m ≤ t*(m/t+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div m t
    have := Nat.mod_lt m ht
    omega
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (bits_pos _).le (Nat.le_ceil _) _)
  rw [← bits_pow]
  apply bits_mono
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) ha.le

theorem powered {t r l : ℕ} (D : ℕ) (pw : 0 < w) (hw : w < l) (hr : (r:ℝ) ≤ bits (t*w)) :
    ∀ᶠ m : ℕ in atTop, (m/t+1+1)^D*r^(m/t+1) ≤ 2^(m*l) := by
  have pl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [absorb (t*w*log 2) D (((l:ℝ)-w)*log 2) (by positivity)
    (by positivity)] with m h
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← bits_pow]
  apply (log_le_log_iff (mul_pos (by positivity) (bits_pos _)) (by positivity)).mp
  rw [log_mul (by positivity) (bits_pos _).ne',bits,log_rpow (by norm_num),
     log_pow,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  have le : ((m/t:ℕ):ℝ)+1+1 ≤ (m:ℝ)+2 := by
    linarith only [show ((m/t:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast Nat.div_le_self m t]
  have e := mul_le_mul_of_nonneg_left (log_le_log (by positivity) le) (Nat.cast_nonneg (α:=ℝ) D)
  have f : (t:ℝ)*((m/t:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.mul_div_le m t
  linarith only [h,e,mul_le_mul_of_nonneg_right f (mul_pos pw pl).le]

end Blocks

/-- The exact rectangular exponent used in constructing the test tensors of
Appendix A, deduced directly from the finite-size upper bound. -/
theorem rectangular_exponent (K : Type u) [Field K] [Infinite K] : Exponent K := by
  intro x y z w px py pz eq pw l lw
  obtain ⟨hi,e⟩ := Blocks.shape px py pz eq pw
  obtain ⟨t,ht,hb⟩ := Blocks.block_bound K hi
    (show _ < (w+(l:ℝ))/2 by rw [e];linarith)
  obtain ⟨D,run⟩ := amplify_mm K (Blocks.size t (w*(1-x)*(1-z)))
    (Blocks.size t (w*(1-x)*(1-y))) (Blocks.size t (w*(1-y)*(1-z)))
  filter_upwards [Blocks.powered (l:=l) D (by positivity) (by linarith) hb] with m hm
  exact ((run _).pad hm).crop (Blocks.covered m ht hi.1)
    (Blocks.covered m ht hi.2.1) (Blocks.covered m ht hi.2.2.1)

end BorderRank.Tripod
