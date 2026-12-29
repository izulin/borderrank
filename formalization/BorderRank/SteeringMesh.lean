import BorderRank.SteeringClock

/-! The integer polynomial mesh and raw wire sizes. -/
noncomputable section
namespace BorderRank.Steering.Clock
open Real
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k u D W : ℕ}

theorem mesh_le (d : 10 ≤ D) : mesh D ≤ 2 * D^6 := by
  have e : 1 < D^6 := one_lt_pow₀ (by omega) (by decide)
  have q := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) e
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.clog 2 (D^6) ≤ (Nat.clog 2 (D^6)).pred + 1 by rw [Nat.pred_eq_sub_one]; omega)
  rw [pow_succ' 2 (Nat.clog 2 (D^6)).pred] at h
  unfold mesh
  omega

theorem mesh_ge (D : ℕ) : D^6 ≤ mesh D := Nat.le_pow_clog (by decide) _

theorem mesh_divides {E : ℕ} (h : D ≤ E) : mesh D ∣ mesh E :=
  Nat.pow_dvd_pow _ (Nat.clog_mono_right _ (Nat.pow_le_pow_left h _))

theorem next_mesh (d : 10 ≤ D) : mesh (D+1) ≤ 4*mesh D := by
  have u : 10*(D+1) ≤ 11*D := by omega
  have h := Nat.pow_le_pow_left u 6
  rw [mul_pow,mul_pow] at h
  have a := mesh_le (show 10 ≤ D+1 by omega)
  have b := mesh_ge D
  omega

theorem mesh_exact (hk : 200 ≤ k) (hd : D ≤ R k) (hu : R k ≤ u) :
    (2*mesh D) * unit k u D = M k u := by
  have h := large hk
  have e : Nat.clog 2 (D^6) ≤ k*6 := Nat.clog_le_of_le_pow (by
    rw [pow_mul]; exact Nat.pow_le_pow_left hd _)
  unfold unit
  apply Nat.mul_div_cancel'
  unfold mesh M
  rw [← pow_succ']
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _

theorem M_pos (hk : 200 ≤ k) (u : ℕ) : 0 < M k u := by
  have e : 1 < 2^(2*k) := one_lt_pow₀ (by decide) (by omega)
  unfold M
  exact Nat.mul_pos (by omega) (by positivity)

theorem unit_pos (hk : 200 ≤ k) (hd : D ≤ R k) (hu : R k ≤ u) :
    0 < unit k u D :=
  Nat.pos_of_mul_pos_left (by rw [mesh_exact hk hd hu]; exact M_pos hk u :
    0 < (2*mesh D) * unit k u D)

theorem M_double (hk : 200 ≤ k) (hu : R k ≤ u) : M k (u+1) = 2*M k u := by
  have h := large hk
  unfold M
  rw [show u + 1 - 2202*k = (u-2202*k)+1 by omega,pow_succ]
  ring

theorem M_value (hk : 200 ≤ k) (hu : R k ≤ u) :
    (M k u:ℝ) * (R k:ℝ)^2202 = ((R k:ℝ)^2-1) * 2^u := by
  have h := large hk
  have a : 1 ≤ 2^(2*k) := Nat.one_le_pow _ _ (by decide)
  unfold M R
  rw [Nat.cast_mul,Nat.cast_sub a]
  push_cast
  rw [← pow_mul,← pow_mul,mul_comm k 2,mul_comm k 2202,mul_assoc,← pow_add,
    Nat.sub_add_cancel (by omega)]

theorem M_budget (hk : 200 ≤ k) (hu : R k ≤ u) :
    M k u * R k ^ 2200 ≤ 2^u := by
  have a := M_value hk hu
  have b : (0:ℝ) < R k := by unfold R; positivity
  have t : (M k u:ℝ) * (R k:ℝ)^2200 ≤ 2^u := by
    apply le_of_mul_le_mul_right _ (pow_pos b 2)
    rw [mul_assoc,← pow_add,show 2200+2 = 2202 by decide]
    linarith only [a,show (0:ℝ) ≤ 2^u by positivity]
  exact_mod_cast t

theorem probability {p : ℕ} (d : 10 ≤ D) (b : p+2 ≤ 4 * D^6) :
    (2:ℝ) / (D:ℝ)^30 < 1/((p:ℝ)+2) ∧ 1/((p:ℝ)+2) < 1-2/(D:ℝ)^30 := by
  have d' : (10:ℝ) ≤ D := by exact_mod_cast d
  have t : (8:ℝ) < (D:ℝ)^24 := by
    have t := pow_le_pow_left₀ (by norm_num) d' 24
    linarith
  have b' : (p:ℝ)+2 ≤ 4*(D:ℝ)^6 := by exact_mod_cast b
  have a : (2:ℝ)/(D:ℝ)^30 < 1/((p:ℝ)+2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,show 30=24+6 by decide,pow_add]
    linarith [mul_lt_mul_of_pos_right t (by positivity : (0:ℝ) < (D:ℝ)^6)]
  have c : (1:ℝ)/((p:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by simp)
  exact ⟨a,by linarith⟩

theorem raw (d : 10 ≤ D) (hw : D^110 ≤ W) {p : ℕ} (b : p+2 ≤ 4 * D^6) :
    (D^30)^3 ≤ W/(p+1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  apply le_trans _ hw
  have v : 4 ≤ D^14 :=
    le_trans (show 4 ≤ 10^14 by decide) (Nat.pow_le_pow_left d _)
  apply le_trans (Nat.mul_le_mul_left _ (show p+1 ≤ D^14*D^6 by nlinarith))
  apply le_of_eq
  rw [← pow_mul,← pow_add,← pow_add]

theorem moves (hk : 200 ≤ k) (d : 10 ≤ D) (hd : D ≤ R k) (hu : R k ≤ u)
    (hw : D^110 ≤ W) (j : ℕ) (hj : j < mesh D) :
    ∃ p, (p+2) * unit k u D = M k u - j*unit k u D ∧
      (D^30)^3 ≤ W/(p+1) ∧ (2:ℝ)/(D:ℝ)^30 < 1/((p:ℝ)+2) ∧
      1/((p:ℝ)+2) < 1-2/(D:ℝ)^30 := by
  have f := mesh_le d
  let p := 2*mesh D-j-2
  have a : p+2 ≤ 4*D^6 := by unfold p; omega
  refine ⟨p,?_,raw d hw a,probability d a⟩
  rw [← mesh_exact hk hd hu, ← Nat.sub_mul]
  have h : p+2 = 2*mesh D-j := by unfold p; omega
  rw [h]

end BorderRank.Steering.Clock
