import BorderRank.TripodHeatClock

/-! When one deadline enters its final interval, the other heat kernels
at that state are bounded by the local sum from deadline pruning. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem radius_lower (y : Triple) : ‖y‖^2 ≤ 4/3 * radius y := by
  have h := norm_square_bound y
  rw [Fin.sum_univ_three] at h
  unfold radius dot
  linarith only [h]

namespace Live
variable {g : Contest} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ} (a : Live g u x I)
include a

theorem stop_radius (lo : Reserve) (hi : i ∈ I) (ht : remaining g.Λ x i ≤ 2*g.b) :
    ‖offset g.α x‖ ≤ g.C*g.d := by
  have hr := (a.good.hot (g.penalty_pos _ _) a.pos a.sub a.eq i hi).near lo
    g.b_ge (a.good.times _ hi) (radius_pos _) ht
  have hC : 4/3*10^33*g.B₀ ≤ g.C^2 := by
    have hc := le_self_pow₀ (show 1 ≤ g.C by linarith [g.Cbig]) (show 2 ≠ 0 by decide)
    linarith only [hc,g.base,g.cap]
  have h : ‖offset g.α x‖^2 ≤ (g.C*g.d)^2 := by
    unfold Contest.b at hr
    linarith only [radius_lower (offset g.α x),hr,mul_le_mul_of_nonneg_right hC (sq_nonneg g.d)]
  exact le_of_sq_le_sq h (mul_nonneg (by linarith [g.Cbig]) (by linarith [g.unit]))

theorem distance_bound (hi : i ∈ I) (ht : remaining g.Λ x i ≤ 2*g.b)
    (j : ℕ) (hj : j ∈ I) : g.d^2 + distance i j ≤ 4*remaining g.Λ x j := by
  have h₀ : g.d^2 ≤ g.b := le_mul_of_one_le_left (sq_nonneg _) (by linarith [g.base])
  have h₁ := a.good.times i hi
  have h₂ := a.good.times j hj
  unfold remaining at *
  rcases le_total i j with hij|hij
  · have hd : distance i j = j-i := by unfold distance;omega
    rw [hd,Nat.cast_sub hij]
    have hl : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
    linarith only [ht,h₀,h₁,h₂,mul_le_mul_of_nonneg_right rate_range.1 hl,g.bp]
  · have hd : distance i j = i-j := by unfold distance;omega
    rw [hd,Nat.cast_sub hij]
    have hl : 0 ≤ (i:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hij)
    linarith only [ht,h₀,h₁,h₂,mul_le_mul_of_nonneg_right rate_range.1 hl,g.bp]

theorem near_bound (hi : i ∈ I) (ht : remaining g.Λ x i ≤ 2*g.b) :
    baseSum I g.f (remaining g.Λ x) (radius (offset g.α x)) ≤
      4 * near g.S (g.d^2) (fun j => 1/g.f j^2) i := by
  have hd : 0 < g.d := by linarith [g.unit]
  unfold near
  rw [mul_sum]
  apply le_trans (b:=∑ j ∈ I, 4*(1/g.f j^2*weight (g.d^2) i j))
  · apply sum_le_sum
    intro j hj
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (gaussian_le (a.good.tp hj) (radius_pos _)).trans
    unfold weight
    rw [mul_one_div,div_le_div_iff₀ (a.good.tp hj) (by positivity),one_mul]
    exact a.distance_bound hi ht j hj
  exact sum_le_sum_of_subset_of_nonneg a.sub (fun j _ _ => by unfold weight; positivity)

theorem stop_fee (lo : Reserve) (hi : i ∈ I) (ht : remaining g.Λ x i ≤ 2*g.b) :
    g.f i * √(g.U/(g.M * logarithm (g.d^2) g.M)) ≤ g.C * exp (depth x-u) := by
  let L := logarithm (g.d^2) g.M
  let Z := depth x-u
  have hm := g.mp
  have hd : 0 < g.d := by linarith [g.unit]
  have hL : 0 < L := log_pos (by linarith [show 0 < (g.M:ℝ)/g.d^2 by positivity])
  have hC : 0 < g.C := by linarith [g.Cbig]
  have hp := a.good.fp hi
  have hU := g.up
  have h₁ : g.penalty u x ≤ 64*L*(1/g.f i^2) := by
    unfold L
    linarith only [a.good.excess lo (radius_pos _) a.pos,
      a.near_bound hi ht,g.sparse i (a.sub hi)]
  have h₂ : exp (-2*Z) = (exp Z ^2)⁻¹ := by
    rw [neg_mul,exp_neg,two_mul,exp_add,sq]
  unfold Contest.penalty at h₁
  rw [h₂] at h₁
  have he : 0 < exp Z := exp_pos _
  change g.f i*√(g.U/(g.M*L)) ≤ g.C * exp Z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  field_simp at h₁ ⊢
  have h₃ : 64*10^8 ≤ g.C^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) g.Cbig 2)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ L*g.M*(exp Z)^2 by positivity)]

end Live
end BorderRank.Tripod.Capped.Heat
