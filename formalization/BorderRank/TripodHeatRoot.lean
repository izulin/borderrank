import BorderRank.TripodHeatGame

/-! Lower bound for the heat score at the initial state, uniformly
over the target displacement and the initial output. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem origin_depth (o : Fin 3) : depth ⟨o,0⟩ = 0 := by simp [depth,dot]

theorem short_exp {v : ℝ} (hv : v ≤ 8) : exp v ≤ 3^8 := by
  apply (exp_le_exp.mpr hv).trans
  have e : exp 8 = (exp 1)^8 := by rw [← exp_nat_mul];norm_num
  rw [e]
  have d := Real.exp_bound' (show (0:ℝ) ≤ 1 by norm_num) le_rfl (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at d
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith) _

theorem reserve_root {b T r : ℝ} (hb : 0 < b) (ht : b ≤ T)
    (hr : 0 ≤ r) (hv : r/T ≤ 8) :
    coeff b * E b T r ≤ G T r/10 := by
  have hp := hb.trans_le ht
  have hc := coeff_pos hb
  have hd := dec_pos hp
  have hy := dec_pos (add_pos_of_pos_of_nonneg hb hr)
  have hg := G_pos hp r
  have hA := Apos
  have h₁ : E b T r ≤ decay T*H T r := by
    unfold E
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hd.le)
  apply (mul_le_mul_of_nonneg_left h₁ hc.le).trans
  rw [wide_ratio hp,← mul_assoc,← mul_assoc]
  have h₂ := mul_le_mul (coeff_high hb ht) (short_exp (show r/T/2 ≤ 8 by linarith))
    (exp_pos _).le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₂ hg.le,hg]

namespace Contest
variable (g : Contest)

theorem start_radius (o : Fin 3) : radius (offset g.α ⟨o,0⟩) ≤ 36*g.M := by
  have h₁ := one_le_sqrt.mpr g.ml
  have h₂ (i : Fin 3) : (offset g.α ⟨o,0⟩ i)^2 ≤ 16*g.M := by
    have he : |offset g.α ⟨o,0⟩ i| ≤ 4*√(g.M:ℝ) := by
      have hl := abs_le.mp ((coord_le _ i).trans (Move.unit_le o))
      have ha := g.low
      have hb := g.high
      simp [offset,coordinate,proj,dot,thirds]
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,mul_pow,sq_sqrt g.mp.le] at hh
    linarith
  unfold radius dot
  linarith only [h₂ 0,h₂ 1,h₂ 2]

theorem start (o : Fin 3) : 1/2 ≤ g.value 0 ⟨o,0⟩ := by
  let x : Position := ⟨o,0⟩
  let T := remaining g.Λ x
  let r := radius (offset g.α x)
  have hr : 0 ≤ r := radius_pos _
  have hr' : r ≤ 36*g.M := g.start_radius o
  have bounds (i) (hi : i ∈ g.S) : 5*g.M ≤ T i ∧ T i ≤ 8*g.M := by
    simpa [T,remaining,x,origin_depth] using g.time_range hi
  have ht (i) (hi : i ∈ g.S) : g.b ≤ T i := by linarith only [g.margin,g.bp,bounds i hi]
  have a : Eligible g.S g.f T g.b := ⟨g.b_ge,g.nonempty,g.fees,ht⟩
  have hv (i) (hi : i ∈ g.S) : r/T i ≤ 8 :=
    (div_le_iff₀ (a.tp hi)).mpr (by linarith only [bounds i hi,hr',g.mp])
  have he : reserveSum g.S g.f T g.b r ≤ baseSum g.S g.f T r/10 := by
    rw [baseSum,sum_div]
    apply sum_le_sum
    intro i hi
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (reserve_root g.bp (ht i hi) hr (hv i hi)) (by positivity)
  have hG (i) (hi : i ∈ g.S) : 1/(10^5*g.M) ≤ G (T i) r := by
    have hm := g.mp
    have hi' := a.tp hi
    rw [G,neg_div,exp_neg,← one_div,div_div]
    field_simp
    have h₁ := mul_le_mul (short_exp (hv i hi)) (bounds i hi).2 (a.tp hi).le (by norm_num)
    linarith only [h₁,hm]
  have hl : g.U / (10^5*g.M) ≤ baseSum g.S g.f T r := by
    rw [U,sum_div]
    apply sum_le_sum
    intro i hi
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (hG i hi) (by positivity)
  have hD : g.penalty 0 x ≤ baseSum g.S g.f T r/10 := by
    have hm := g.mp
    have hp := g.up
    have hx : depth x = 0 := origin_depth o
    rw [penalty,hx,sub_zero,mul_zero,exp_zero,one_mul]
    apply le_trans _ (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 10))
    rw [div_div]
    field_simp
    linarith
  apply le_trans _ (score_le (r:=r) (D:=g.penalty 0 x) (f:=g.f) g.nonempty (subset_refl _) ht)
  have hd : (reserveSum g.S g.f T g.b r + g.penalty 0 x) / baseSum g.S g.f T r ≤ 1/5 :=
    (div_le_iff₀ (a.bp r)).mpr (by linarith)
  unfold score
  linarith

end Contest
end BorderRank.Tripod.Capped.Heat
