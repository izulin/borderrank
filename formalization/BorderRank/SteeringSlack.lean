import BorderRank.SteeringCapacity
import BorderRank.SteeringPopulation

/-! Length recovered when the auxiliary degrees are reduced. -/
noncomputable section
namespace BorderRank.Steering.Clock
open Resize
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 3000

variable {k u : ℕ}

theorem scale_identity (hk : 200 ≤ k) (hu : R (k+1) ≤ u) :
    M k u + 3*2^2200*2^(u-2202*(k+1)) = 2^2200*M (k+1) u := by
  have h := large (by omega : 200 ≤ k+1)
  have step : u-2202*k = 2202+(u-2202*(k+1)) := by omega
  have b : 1 ≤ 2^(2*k) := Nat.one_le_pow _ _ (by decide)
  have c : (2^(2*k)-1)*4+3 = 2^(2*(k+1))-1 := by
    rw [mul_add, pow_add]; omega
  unfold M
  rw [step,pow_add _ 2202,← c]
  ring

theorem slack_nat (hk : 200 ≤ k) (hu : R (k+1) ≤ u) :
    ∃ T : ℕ, R (k+1)^300 ≤ T ∧ M k u ≤ (R (k+1))^2*T ∧
      M k u + 3*T = 2^2200*M (k+1) u := by
  have h := large (by omega : 200 ≤ k+1)
  let T := 2^2200 * 2^(u-2202*(k+1))
  have w : T* (2^(2*(k+1))-1) = 2^2200*M (k+1) u := by unfold M T; ring
  have z : M k u + 3*T = 2^2200*M (k+1) u := by
    rw [← scale_identity hk hu]
    unfold T; ring
  refine ⟨T,?_,?_,z⟩
  · unfold R T
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans (b := 2^2200*M (k+1) u) (by omega)
  rw [← w,mul_comm]
  apply Nat.mul_le_mul_right
  unfold R
  rw [← pow_mul,mul_comm (k+1)]
  exact Nat.sub_le _ _

theorem crop_real {x y r T z L L' a b : ℝ}
    (hr : 2^200 ≤ r) (t : r^300 ≤ T) (m : L' ≤ r^2*T)
    (eq : L'+3*T = 2^2200*L)
    (hz : 1 ≤ z*r) (ha : z*L ≤ a+2) (hb : b ≤ (z+1/r^4)*L')
    (aux : x+y ≤ r^240) :
    b+x+y ≤ 2^2200*a := by
  have hp : 1 ≤ r := le_trans (by norm_num) hr
  have hq : 0 < r := by linarith
  have ht : 0 ≤ T := le_trans (by positivity) t
  have hgap : 2^2200*2 ≤ r^12 := by
    have u := pow_le_pow_left₀ (by norm_num) hr 12
    rw [← pow_mul] at u
    rw [← pow_succ]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) u
  have hb' : b*r ≤ z*L'*r+T := by
    have f : 1/r^4 * L' * r ≤ T := by
      field_simp
      exact m.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide)) ht)
    linarith [mul_le_mul_of_nonneg_right hb hq.le]
  have spill : (x+y+2^2200*2)*r ≤ 2*T := by
    have e := (pow_le_pow_right₀ hp (by decide : 241 ≤ 300)).trans t
    have f := (pow_le_pow_right₀ hp (by decide : 13 ≤ 300)).trans t
    linarith [mul_le_mul_of_nonneg_right aux hq.le,mul_le_mul_of_nonneg_right hgap hq.le]
  have q := congrArg (fun c : ℝ => z*c*r) eq
  apply le_of_mul_le_mul_right _ hq
  linarith only [q,hb',spill,mul_le_mul_of_nonneg_left hz ht,
    mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^2200*r)]

theorem crop (hk : 200 ≤ k) (hu : R (k+1) ≤ u)
    {a v : Steering.Sizes} {o : Fin 3} (z : Fin 3 → ℝ) {H K : ℕ}
    (hz : ∀ i, 1 ≤ z i * (R (k+1):ℝ))
    (ha : ∀ i, z i * M (k+1) u ≤ a i + (2:ℝ))
    (hv : ∀ i, (v i:ℝ) ≤ (z i + 1/(R (k+1):ℝ)^4) * M k u)
    (aux : K+H ≤ R (k+1)^240) : Slack a v o H K (2^2200) := by
  obtain ⟨T,t,m,e⟩ := slack_nat hk hu
  have r : 2^200 ≤ R (k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  intro i _
  have w := crop_real (x := K) (y := H) (T := T) (by exact_mod_cast r)
    (by exact_mod_cast t) (by exact_mod_cast m) (by exact_mod_cast e)
    (hz i) (ha i) (hv i) (by exact_mod_cast aux)
  exact_mod_cast w

end BorderRank.Steering.Clock
