import BorderRank.TripodSchedule
import BorderRank.TripodCovariance

/-! The exact first-halving compensation eliminates the linear dependence
of expected price on the output at entry. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Steering GoodPath
open Walk (Size)
set_option maxHeartbeats 1500000

theorem shape_split (x y z : Position) :
    stepShape x z = stepShape x y + stepShape y z := by
  unfold stepShape
  abel

theorem price_split {h t : ℝ} (ht : h = log 2+t) (x y z : Position) :
    stepPrice h x z = stepPrice (log 2) x y + stepPrice t y z := by
  simp only [stepPrice,dot_sub,ht]
  ring

theorem half_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem half_lower : 1/2 ≤ log 2 := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at ht
  linarith

theorem dot_first (d v : Triple) (a : ℝ) : dot (a • d) v = a*dot d v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

namespace Schedule
variable {r : ℕ} {a b : Size} {d : Triple} {h ε : ℝ} (s : Schedule (r:=r) a b d h ε)

def initial := (exp (-s.t)-1) • d

theorem initial_total (hd : total d = 0) : total s.initial = 0 := by
  rw [initial,total_smul,hd,mul_zero]

theorem initial_le : ‖s.initial‖ ≤ ‖d‖ := by
  rw [initial,norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [abs_le]
  constructor <;> linarith [exp_pos (-s.t),
    exp_le_one_iff.mpr (neg_nonpos.mpr s.more.time_nonneg)]

theorem time_le : s.t ≤ h := by linarith [s.elapsed,half_lower]
theorem error_le : s.δ ≤ ε := by linarith [s.error,s.one.nonneg]
include s in
theorem one_error : 1/(r:ℝ) ≤ ε := by linarith [s.error,s.more.nonneg]

theorem one_path (x : Position) :
    (Move.run s.first x).All (fun y => ‖stepShape x y‖ ≤ 26) :=
  all_imp (step_bounds s.one.time half_upper le_rfl x) (fun y hy => by simpa using hy.1)

theorem output_cancel (x : Position) :
    ‖avg (Move.run s.first x) entrance - (1/2:ℝ) • entrance x‖ ≤ ‖d‖ + 42*(1/r) := by
  have he := s.one.output_center x
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),avg_centered] at he
  change _ ≤ ‖s.initial‖+_ at he
  have eq :
      avg (Move.run s.first x) entrance - (1/2:ℝ) • entrance x =
      -(Move.unit x.out - avg (Move.run s.first x) (fun y => Move.unit y.out) -
        (1-(2:ℝ)⁻¹) • entrance x) := by
    unfold entrance
    rw [avg_sub,avg_const]
    ext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq,norm_neg]
  exact he.trans (add_le_add s.initial_le le_rfl)

theorem cost (hd : total d = 0) (hs : ‖d‖ ≤ 1) (x : Position) :
    |(Move.run (s.first++s.rest) x).expect (stepPrice h x) + 3/2*h*dot d d| ≤
      phaseK*(‖d‖^2+ε) := by
  let μ := Move.run s.first x
  let g := fun y => (Move.run s.rest y).expect (stepPrice s.t y)
  let q := 1-exp (-s.t)
  have hq : 0 ≤ q := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr s.more.time_nonneg))
  have hq' : q ≤ 1 := sub_le_self _ (exp_pos _).le
  have h₁ :
      |μ.expect (stepPrice (log 2) x) + 3/2*log 2*dot s.initial s.initial +
        3/2*(1-exp (-log 2))*dot s.initial (entrance x)| ≤ 4000*(‖s.initial‖^2+1/r) :=
    s.one.price (s.initial_total hd) (s.initial_le.trans hs) x
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),
    show dot s.initial (entrance x) = -q*dot d (entrance x) by
      rw [initial,dot_first];unfold q;ring] at h₁
  have h₂ : |μ.expect (fun y => g y + 3/2*s.t*dot d d + 3/2*q*dot d (entrance y))| ≤
      4000*(‖d‖^2+s.δ) := expect_bound _ _ (s.more.price hd hs)
  rw [Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_mul,avg_dot] at h₂
  have h₃ := (dot_le d _).trans
    (mul_le_mul_of_nonneg_left (s.output_cancel x) (by positivity))
  rw [dot_sub,dot_smul] at h₃
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hq).trans
    (mul_le_of_le_one_left (by positivity) hq')
  rw [← abs_of_nonneg hq,← abs_mul] at h₄
  have h₅ (v : Triple) (hv : ‖v‖ ≤ ‖d‖) : |log 2 * dot v v| ≤ 3*‖d‖^2 := by
    rw [abs_mul,abs_of_nonneg (by linarith [half_lower] : 0 ≤ log 2)]
    apply (mul_le_of_le_one_left (abs_nonneg _) half_upper).trans
    apply (dot_le _ _).trans
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  have h₆ : (Move.run (s.first++s.rest) x).expect (stepPrice h x) =
      μ.expect (stepPrice (log 2) x) + μ.expect g := by
    rw [Move.run_append,← Law.expect_add]
    congr 1
    funext y
    rw [show stepPrice h x = fun z => stepPrice (log 2) x y + stepPrice s.t y z from
      funext (price_split s.elapsed x y),Law.expect_add,Law.expect_const]
  rw [h₆,s.elapsed,phaseK,abs_le]
  unfold μ at h₁ h₂ ⊢
  constructor <;> linarith only [s.error,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₄,
    abs_le.mp (h₅ d le_rfl),abs_le.mp (h₅ s.initial s.initial_le),
    pow_le_pow_left₀ (norm_nonneg _) s.initial_le 2, sq_nonneg ‖d‖,
    mul_le_mul_of_nonneg_right hs s.one.nonneg,s.one.nonneg,s.more.nonneg]

end Schedule
end BorderRank.Tripod.Capped
