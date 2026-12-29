import BorderRank.HeatChange
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {T r b L c w t : ℝ}

theorem Scale.invP (s : Scale) (i : ℤ) : (s.p i)⁻¹ = s.p (-i) := (zpow_neg _ _).symm

theorem Scale.d (s : Scale) : decay (s.p 6400) = s.p (-100) := by
  unfold decay Scale.p δ
  rw [← rpow_intCast,← rpow_mul s.pos.le,← rpow_intCast]
  norm_num

def coeff (b : ℝ) := 1/(10^30*decay b)
theorem coeff_pos (hb : 0 < b) : 0 < coeff b := by
  have := dec_pos hb
  unfold coeff;positivity
theorem coeff_low (hb : 1 ≤ b) : 1/10^30 ≤ coeff b := by
  have l : decay b ≤ 1 := (dec_mono one_pos hb).trans (by simp [decay])
  have p := dec_pos (show 0 < b by linarith)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
theorem coeff_high (hb : 0 < b) (h : b ≤ T) : coeff b * decay T ≤ 1/10^30 := by
  have p := dec_pos hb
  unfold coeff
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [dec_mono hb h]

theorem Apos : 0 < A := by unfold A;positivity
theorem Amax : A ≤ 10^14 := by
  have e : exp 16 ≤ 3^16 := by
    rw [show (16:ℝ) = 16 * 1 by norm_num,show (16:ℝ)*1 = (16:ℕ)* (1:ℝ) by norm_num,
      exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by
      have d := Real.exp_bound' (show (0:ℝ) ≤ 1 by norm_num) le_rfl (show 0 < 3 by decide)
      norm_num [Finset.sum_range_succ,Nat.factorial] at d
      linarith) _
  unfold A;linarith

def W (b T r : ℝ) := (G T r + coeff b*(decay T*H T r))/T

theorem Wpos (hb : 0 < b) (ht : 0 < T) (r : ℝ) : 0 < W b T r := by
  have := coeff_pos hb
  have := H_pos ht r
  have := dec_pos ht
  have := G_pos ht r
  unfold W;positivity

theorem g_le (hb : 0 < b) (ht : 0 < T) (r : ℝ) : G T r/T ≤ W b T r := by
  apply div_le_div_of_nonneg_right _ ht.le
  have := coeff_pos hb
  have := H_pos ht r
  have := dec_pos ht
  exact le_add_of_nonneg_right (by positivity)

structure Window (s : Scale) (b T r : ℝ) : Prop where
  base : 1 ≤ b
  regular : b ≤ T
  pos : 0 ≤ r
  rad : b+r = s.p 6400
  time : s.p 6300 ≤ T

namespace Window
variable (z : Window s b T r)
include z
theorem bp : 0 < b := by linarith [z.base]
theorem tp : 0 < T := (s.pp _).trans_le z.time
theorem rp : 0 < b+r := z.rad.symm ▸ s.pp _
theorem rsmall : s.O 6400 r := B.of_pos z.pos (by rw [← z.rad]; linarith [z.bp])
theorem short : s.O (-6300) T⁻¹ :=
  B.of_pos (inv_pos.mpr z.tp).le ((inv_anti₀ (s.pp _) z.time).trans_eq
    (by rw [s.invP]))
theorem other : s.O (-6400) (b+r)⁻¹ := by
  rw [z.rad,s.invP];exact B.pwr _ _
theorem params {m a₀ : ℝ} (hm : |m| ≤ 10^40) (ha : |a₀| ≤ 10^40) :
    Param s T⁻¹ m 0 a₀ r T⁻¹ 0 :=
  ⟨B.self (inv_pos.mpr z.tp).le, by simp [Scale.B,(inv_pos.mpr z.tp).le],
    z.short.up,B.scalar m hm,B.scalar 0,B.scalar _ ha,z.rsmall⟩

theorem after (h : Kick s L c w) : 0 < T-w ∧ 0 < b+r+(L+c) := by
  have l := ((h.lin.sum h.quad).right z.other).short
  have u := (h.time.right z.short).short
  rw [← div_eq_mul_inv,abs_le] at l u
  exact ⟨by linarith [(div_le_iff₀ z.tp).mp u.2,z.tp],
    by linarith [(le_div_iff₀ z.rp).mp l.1,z.rp]⟩

theorem strong :
    s.p (-102)*W b T r ≤ coeff b*source b T r := by
  have a := z.bp
  have h := z.tp
  have p := dec_pos h
  have c := coeff_pos a
  have y := H_pos h r
  have g := G_pos h r
  have l : s.p (-102) ≤ coeff b * decay (b+r)/4 := by
    rw [z.rad,s.d]
    have gg : 10^40*s.p (-101) ≤ s.p (-100) := s.grow (-101)
    linarith only [s.mono (show (-102:ℤ) ≤ -101 by decide),
      gg,mul_le_mul_of_nonneg_right (coeff_low z.base) (s.pp (-100)).le,
      s.pp (-101)]
  have d := s.tiny (show (-102:ℤ) ≤ -1 by decide)
  have u : s.p (-102) ≤ (1+r/T)/32 := by linarith [div_nonneg z.pos h.le]
  unfold W source
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.le
  linarith only [mul_le_mul_of_nonneg_right l g.le,
    mul_le_mul_of_nonneg_right u (mul_pos c (mul_pos p y)).le]

end Window
end BorderRank.Tripod.Capped.Heat
