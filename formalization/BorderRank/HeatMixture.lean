import BorderRank.HeatPool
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

namespace Pool
variable (l : Pool s I H T b r D)
include l

theorem slopePos : 0 ≤ slopeSum I H T r/baseSum I H T r :=
  l.slopeLow fun i hi => (inv_pos.mpr (l.band i hi).tp).le

theorem wp : 0 ≤ weightSum I H T b r := by
  apply sum_nonneg
  intro i hi
  have z := l.band i hi
  exact mul_nonneg (by positivity) (Wpos z.bp z.tp r).le

theorem params (hl : s.p 740 ≤ h) (hu : h ≤ s.p 750) :
    Data s (3*weightSum I H T b r/baseSum I H T r) r
      (slopeSum I H T r/baseSum I H T r) h (D/baseSum I H T r)
      ((narrow I H T r).mul (baseSum I H T r)⁻¹)
      ((wide I H T b r).mul (baseSum I H T r)⁻¹) := by
  have g := l.gp
  have w := l.wp
  obtain ⟨i,hi⟩ := l.nonempty
  refine ⟨l.slopePos,div_le_div_of_nonneg_right (by linarith [l.weights]) g.le,
    B.of_pos l.slopePos l.slopeHigh, B.of_pos (by positivity) l.upper,(l.band i hi).rsmall,
    hl,B.of_pos ((s.pp _).le.trans hl) hu,?_,?_,?_,?_,div_nonneg l.dpos.le g.le,?_,?_⟩
  · simp [Jet.mul,g.ne']
  · simp [Jet.mul,div_eq_mul_inv,mul_comm]
  · rw [Jet.gen_mul,narrow_gen,mul_zero]
  · rw [Jet.gen_mul,← div_eq_inv_mul,← mul_div_assoc,← neg_div,div_le_div_iff_of_pos_right g]
    have h' : 3*s.p (-103) ≤ s.p (-102) := by
      exact (mul_le_mul_of_nonneg_right (by norm_num) (s.pp _).le).trans (s.grow _)
    linarith only [l.gen,mul_le_mul_of_nonneg_right h' w]
  · simp only [Jet.mul,wide_val,← div_eq_inv_mul,le_div_iff₀ g]
    linarith only [l.rp]
  simp only [Jet.mul,wide_val,← div_eq_inv_mul,← add_div,div_le_iff₀ g]
  linarith only [l.gp']

theorem models (m : Kick s L c w) :
    Jet.Models s (3*weightSum I H T b r/baseSum I H T r)
      ((narrow I H T r).mul (baseSum I H T r)⁻¹)
      (baseSum I H (fun i => T i-w) (r+(L+c))/baseSum I H T r) L c w ∧
    Jet.Models s (3*weightSum I H T b r/baseSum I H T r)
      ((wide I H T b r).mul (baseSum I H T r)⁻¹)
      (reserveSum I H (fun i => T i-w) b (r+(L+c))/baseSum I H T r) L c w := by
  have a := (l.wide_est m).mul (baseSum I H T r)⁻¹
  have u := ((l.narrow_est m).inflate (show weightSum I H T b r ≤ 3*weightSum I H T b r
      by linarith [l.wp])).mul (baseSum I H T r)⁻¹
  rw [abs_of_pos (inv_pos.mpr l.gp),← div_eq_inv_mul,← div_eq_inv_mul] at a u
  exact ⟨u,a⟩

end Pool
end BorderRank.Tripod.Capped.Heat
