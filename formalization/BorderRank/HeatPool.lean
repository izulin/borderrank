import BorderRank.HeatReserve
import BorderRank.HeatSubsolution
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {I : Finset ℕ} {H T : ℕ → ℝ} {b r D ε h L c w : ℝ}

def slopeSum (I : Finset ℕ) (H T : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ I, (1/H i^2)*(G (T i) r/T i)
def weightSum (I : Finset ℕ) (H T : ℕ → ℝ) (b r : ℝ) :=
  ∑ i ∈ I, (1/H i^2)*W b (T i) r
def narrow (I : Finset ℕ) (H T : ℕ → ℝ) (r : ℝ) :=
  Jet.sum I fun i => (gJet (T i) r).mul (1/H i^2)
def wide (I : Finset ℕ) (H T : ℕ → ℝ) (b r : ℝ) :=
  Jet.sum I fun i => ((eJet b (T i) r).mul (coeff b)).mul (1/H i^2)

structure Pool (s : Scale) (I : Finset ℕ) (H T : ℕ → ℝ) (b r D : ℝ) : Prop where
  nonempty : I.Nonempty
  positive : ∀ i ∈ I, 1 ≤ H i
  band : ∀ i ∈ I, Window s b (T i) r
  dpos : 0 < D
  pays : 0 < score I H T b r D

@[simp] theorem narrow_val : (narrow I H T r).val = baseSum I H T r := by
  simp [narrow,Jet.sum,Jet.mul,baseSum]
@[simp] theorem wide_val : (wide I H T b r).val = reserveSum I H T b r := by
  simp [wide,Jet.sum,Jet.mul,reserveSum]
@[simp] theorem narrow_gen : (narrow I H T r).gen r = 0 := by
  simp [narrow,Jet.gen_sum,Jet.gen_mul]
@[simp] theorem narrow_lin : (narrow I H T r).lin = -slopeSum I H T r := by
  simp [narrow,Jet.sum,Jet.mul,slopeSum,sum_neg_distrib]

namespace Pool
variable (l : Pool s I H T b r D)
include l
theorem gp : 0 < baseSum I H T r := by
  apply sum_pos _ l.nonempty
  intro i hi
  have g := G_pos (l.band i hi).tp r
  have h : 0 < H i := zero_lt_one.trans_le (l.positive i hi)
  exact mul_pos (by positivity) g

theorem gp' : reserveSum I H T b r+D < baseSum I H T r := by
  have a := l.pays
  unfold score at a
  exact (div_lt_one l.gp).mp (by linarith)

theorem rp : -(baseSum I H T r)/10 ≤ reserveSum I H T b r := by
  unfold baseSum reserveSum
  rw [← sum_neg_distrib,sum_div]
  apply sum_le_sum
  intro i hi
  have z := l.band i hi
  have d := mul_pos (mul_pos (coeff_pos z.bp) (dec_pos z.tp)) (H_pos z.tp r)
  have t : -(G (T i) r)/10 ≤ coeff b * E b (T i) r := by
    linarith only [reserve z.base z.regular z.pos,d]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 1/H i^2 by positivity)]

theorem narrow_est (m : Kick s L c w) :
    Jet.Models s (weightSum I H T b r) (narrow I H T r)
    (baseSum I H (fun i => T i - w) (r+(L+c))) L c w := by
  apply Jet.Models.finite
  intro i hi
  dsimp only
  have z := ((l.band i hi).g m).mul (1/H i^2)
  rwa [abs_of_nonneg (show 0 ≤ 1/H i^2 by positivity)] at z

theorem wide_est (m : Kick s L c w) :
    Jet.Models s (3*weightSum I H T b r) (wide I H T b r)
    (reserveSum I H (fun i => T i - w) b (r+(L+c))) L c w := by
  unfold weightSum
  rw [mul_sum]
  apply Jet.Models.finite
  intro i hi
  dsimp only
  have z := ((l.band i hi).e m).mul (1/H i^2)
  rwa [abs_of_nonneg (show 0 ≤ 1/H i^2 by positivity),mul_left_comm _ 3] at z

theorem gen :
    (wide I H T b r).gen r ≤ -(s.p (-102)*weightSum I H T b r) := by
  rw [wide,Jet.gen_sum,weightSum,mul_sum,← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have z := l.band i hi
  rw [Jet.gen_mul,Jet.gen_mul,egen z.tp z.rp]
  have h := mul_le_mul_of_nonneg_left (negative z.bp z.tp z.pos) (coeff_pos z.bp).le
  have e : coeff b * generator b (T i) r ≤ -(s.p (-102)*W b (T i) r) :=
    by linarith only [z.strong,h]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 1/H i^2 by positivity)]

theorem slopeLow (he : ∀ i ∈ I, ε ≤ (T i)⁻¹) :
    ε ≤ slopeSum I H T r / baseSum I H T r := by
  rw [le_div_iff₀ l.gp,baseSum,slopeSum,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := G_pos (l.band i hi).tp r
  rw [div_eq_mul_inv _ (T i)]
  linarith only [mul_le_mul_of_nonneg_right (he i hi) (show 0 ≤ 1/H i^2*G (T i) r by positivity)]

theorem slopeHigh :
    slopeSum I H T r / baseSum I H T r ≤ s.p (-6300) := by
  rw [div_le_iff₀ l.gp,baseSum,slopeSum,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := G_pos (l.band i hi).tp r
  have a := (le_abs_self _).trans (l.band i hi).short.abs
  rw [div_eq_mul_inv _ (T i)]
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 1/H i^2*G (T i) r by positivity)]

theorem weights : slopeSum I H T r ≤ weightSum I H T b r := by
  apply sum_le_sum
  intro i hi
  have z := l.band i hi
  exact mul_le_mul_of_nonneg_left (g_le z.bp z.tp _) (by positivity)

theorem upper : 3*weightSum I H T b r/baseSum I H T r ≤ s.p (-6290) := by
  have e : weightSum I H T b r ≤ s.p (-6300)*(2*(baseSum I H T r+reserveSum I H T b r)) := by
    unfold weightSum baseSum reserveSum
    rw [← sum_add_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have z := l.band i hi
    have t := G_pos z.tp r
    have k := H_pos z.tp r
    have u := coeff_pos z.bp
    have v := dec_pos z.tp
    unfold W
    rw [div_eq_mul_inv _ (T i)]
    have a := (le_abs_self _).trans z.short.abs
    have d := weight_control z.base z.regular z.pos
    have j := mul_le_mul d a (inv_pos.mpr z.tp).le (by exact (by positivity : 0 ≤
      G (T i) r+coeff b*(decay (T i)*Heat.H (T i) r)).trans d)
    linarith only [mul_le_mul_of_nonneg_left j (show 0 ≤ 1/H i^2 by positivity)]
  rw [div_le_iff₀ l.gp]
  have h := (s.grow (-6300)).trans (s.mono (show (-6300:ℤ)+1 ≤ -6290 by decide))
  linarith only [e,mul_le_mul_of_nonneg_right h l.gp.le,
    mul_le_mul_of_nonneg_left (show reserveSum I H T b r ≤ baseSum I H T r
      by linarith [l.gp',l.dpos]) (s.pp (-6300)).le,
    mul_pos (s.pp (-6300)) l.gp]

end Pool
end BorderRank.Tripod.Capped.Heat
