import BorderRank.SteeringTransit
import BorderRank.SteeringMartingaleWire

/-! The seed and the lower drift test pay for intermediate wire floors. -/
namespace BorderRank.Steering
noncomputable section
open Real
set_option autoImplicit false
set_option exponentiation.threshold 500
set_option maxHeartbeats 900000

def wire_threshold (κ A : ℝ) := 2*(A+430*log (860/min (1/2) κ))

theorem wire_size_large {κ A X : ℝ} {x : Position} {d j D : ℕ} (hk : 0 < κ)
    (hd : wire_threshold κ A ≤ d) (hp : 1 ≤ D) (hD : D ≤ d+j) (hx : (d:ℝ)-A-30*log D ≤ X)
    (ht : wireTest κ d j x) (hg : ∀ i, 0 ≤ x.gain i) (i : Fin 3) :
    D^400 ≤ actual X x i := by
  let c := min (1/2) κ
  have p : 0 < c := lt_min (by norm_num) hk
  have l : c ≤ 1/2 := min_le_left _ _
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have k : c ≤ κ := min_le_right _ _
  have a : (0:ℝ) < D := by positivity
  have b : (D:ℝ) ≤ d + (j:ℝ) := by exact_mod_cast hD
  have small : c * D ≤ d + 2*x.gain i := by
    rcases le_total d j with q | q
    · linarith [mul_le_mul_of_nonneg_left b p.le,ht q i,
        mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) d),hg i]
    have t : (j:ℝ) ≤ d := by exact_mod_cast q
    linarith [mul_le_mul_of_nonneg_right l a.le,hg i]
  have e := log_le_sub_one_of_pos (show 0 < (D:ℝ) / (860/c) by positivity)
  rw [Real.log_div a.ne' (by positivity),div_div_eq_mul_div] at e
  change 2*(A+430*log (860/c)) ≤ d at hd
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_exp,Real.log_pow]
  push_cast
  linarith

theorem wire_size {κ A X : ℝ} {x : Position} {d j D : ℕ} (hk : 0 < κ)
    (hd : wire_threshold κ A ≤ d) (hp : 1 ≤ D) (hD : D ≤ d+j) (hx : (d:ℝ)-A-30*log D ≤ X)
    (ht : wireTest κ d j x) (hg : ∀ i, 0 ≤ x.gain i) (i : Fin 3) :
    D^150 ≤ actual X x i :=
  (Nat.pow_le_pow_right hp (by decide : 150 ≤ 400)).trans (wire_size_large hk hd hp hD hx ht hg i)

theorem multiple_doublings {d D : ℕ} (hd : 1 ≤ d) (hD : d ≤ D) :
    ∃ m : ℕ, 2*D^30 ≤ 2^m*(2*d^30) ∧ 2^m*(2*d^30) < 4*D^30 ∧
      2^m ≤ 2*D^30 := by
  have e : ∃ n : ℕ, 2*D^30 ≤ 2^n * (2*d^30) := by
    refine ⟨Nat.clog 2 (2*D^30),(Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_⟩
    exact Nat.le_mul_of_pos_right _ (by positivity)
  let m := Nat.find e
  have q : 2^m * (2*d^30) < 4*D^30 := by
    rcases Nat.eq_zero_or_pos m with a | a
    · rw [a,pow_zero,one_mul]
      have t := Nat.pow_le_pow_left hD 30
      have p : 0 < d^30 := by positivity
      omega
    have z := Nat.find_min e (show m-1 < m by omega)
    rw [show m=m-1+1 by omega,pow_succ]
    nlinarith
  refine ⟨m,Nat.find_spec e,q,?_⟩
  have l : 1 ≤ d^30 := Nat.one_le_pow _ _ hd
  nlinarith [Nat.mul_le_mul_left (2^m) l]

theorem charge_doublings {D m : ℕ} (hp : 1 ≤ D) (hm : 2^m ≤ 2*D^30) :
    (m:ℝ)*log 2 ≤ log 2 + 30*log D := by
  have h := log_le_log (by positivity : 0 < (2:ℝ)^m) (show (2:ℝ)^m ≤ 2*(D:ℝ)^30 by exact_mod_cast hm)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  simpa using h

end
end BorderRank.Steering
