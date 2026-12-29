import BorderRank.SteeringFinish
import BorderRank.SteeringSlack
import BorderRank.Batch
import BorderRank.Thin

/-! Square specialization of the final charge and padding argument. -/
namespace BorderRank.Steering
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {F : Type u} [Field F] [Infinite F]

def target (N : ℕ) : ℝ := 9/4 * log N
def horizon (N : ℕ) : ℕ := ⌈(target N + log (target N)/2)/log 2⌉₊
def startTime (N : ℕ) := (horizon N:ℝ)*log 2

theorem start_bounds {N : ℕ} (hw : 1 ≤ target N) :
    target N + log (target N)/2 ≤ startTime N ∧
    startTime N < target N + log (target N)/2 + log 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have t := log_nonneg hw
  refine ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  have a := (lt_div_iff₀ hp).mp (show (horizon N:ℝ)-1 <
      (target N + log (target N)/2)/log 2 by
    unfold horizon
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (target N+log (target N)/2)/log 2 by positivity)])
  unfold startTime
  linarith

theorem start_paid {N : ℕ} (hw : 1 ≤ target N) {s : ℝ} (hs : 1 ≤ s) :
    target N - s - 1 ≤ Phase.paid (startTime N) s := by
  obtain ⟨a,b⟩ := start_bounds hw
  have t := log_nonneg hw
  have p : 0 < target N := by linarith
  have p' : 0 < startTime N := by linarith
  have q : startTime N ≤ 4*target N := by
    linarith [log_le_sub_one_of_pos p, Clock.logtwo.2]
  have l := log_le_log p' q
  rw [log_mul (by norm_num) p.ne', show log 4 = 2*log 2 by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]; ring] at l
  unfold Phase.paid
  linarith [log_nonneg hs,Clock.logtwo.2]

theorem horizon_cost {N : ℕ} (hn : 0 < N) (hw : 1 ≤ target N) :
    (2:ℝ)^(horizon N) ≤ 4 * (N:ℝ)^(9/4:ℝ) * √(log N) := by
  have b := (start_bounds hw).2
  have a : 0 < target N := by linarith
  have h := (exp_lt_exp.mpr b).le
  unfold startTime at h
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2),exp_add,exp_add,
    exp_log (by norm_num : (0:ℝ) < 2),show exp (log (target N)/2) = √(target N) by
      rw [sqrt_eq_rpow,rpow_def_of_pos a]; congr 1; ring] at h
  apply h.trans
  have e : exp (target N) = (N:ℝ)^(9/4:ℝ) := by
    rw [rpow_def_of_pos (by positivity)]; unfold target; rw [mul_comm]
  rw [e]
  have v : √(target N) ≤ 2 * √(log N) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    unfold target
    linarith [log_natCast_nonneg N]
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (N:ℝ)^(9/4:ℝ) by positivity)]

def squarePadding (B s : ℝ) : ℕ := ⌈2*exp (B+s+1)⌉₊

theorem enough {N w H K u : ℕ} {s B x : ℝ}
    (hn : 0 < N) (hw : 1 ≤ target N) (hs : 1 ≤ s)
    (hb : 4/9*Phase.paid (startTime N) s - B ≤ x)
    (hv : 1 ≤ w) (hx : ⌊exp x⌋₊ ≤ w) (hh : 0 < H) (hk : H ≤ K)
    (hu : w*K ≤ H*u) : N ≤ u * squarePadding B s := by
  have v : w ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [mul_comm]
    exact (Nat.mul_le_mul_left w hk).trans hu
  have a : log (N:ℝ) ≤ x + (B+s+1) := by
    have l := start_paid hw hs
    unfold target at l
    linarith
  have e : exp x ≤ 2 * (w:ℝ) := by
    have t : (⌊exp x⌋₊:ℝ) ≤ w := by exact_mod_cast hx
    have z : (1:ℝ) ≤ w := by exact_mod_cast hv
    linarith [Nat.lt_floor_add_one (exp x)]
  have b := exp_le_exp.mpr a
  rw [exp_log (by positivity),exp_add] at b
  have pu : (N:ℝ) ≤ (u:ℝ) * squarePadding B s := calc
    _ ≤ _ := b
    _ ≤ (2*w:ℝ) * exp (B+s+1) := mul_le_mul_of_nonneg_right e (by positivity)
    _ = (w:ℝ) * (2 * exp (B+s+1)) := by ring
    _ ≤ _ := mul_le_mul (by exact_mod_cast v) (Nat.le_ceil _) (by positivity) (by positivity)
  exact_mod_cast pu


/-- Apply the terminal rank estimate to one retained state. The padding
factor and seed multiplicity are independent of the input dimension. -/
theorem terminal {N C H K : ℕ} {a w : Sizes} {o : Fin 3} {s B : ℝ}
    (hn : 0 < N) (hw : 1 ≤ target N) (hs : 1 ≤ s)
    (hh : 4 ≤ H) (hk : H ≤ K) (hv : ∀ i, H^2 ≤ w i)
    (ha : ∀ i, i ≠ o → 1 ≤ a i)
    (hx : ∀ i, ∃ x : ℝ, 4/9*Phase.paid (startTime N) s - B ≤ x ∧ ⌊exp x⌋₊ ≤ w i)
    (d : unitTensor F (C*2^horizon N) ⊵ ofThin (station F a w o H K)) :
    (br (square F N):ℝ) ≤
      (4*C*(br (square F (squarePadding B s)):ℝ)) * (N:ℝ)^(9/4:ℝ) * √(log N) := by
  obtain ⟨m,u,hm,hu,z⟩ := finish F o K hh hv ha
  have h (i) : N ≤ u i * squarePadding B s := by
    obtain ⟨x,lo,hi⟩ := hx i
    exact enough hn hw hs lo ((show 1 ≤ H^2 by nlinarith).trans (hv i)) hi (by omega) hk (hu i)
  have hp : 1 ≤ m := by
    have p : 0 < H^6 := by positivity
    omega
  have e : br (mm F (u 1) (u 2) (u 0)) ≤ C*2^horizon N := by
    have f : unitTensor F (C*2^horizon N) ⊵ batch m (batch 1 (mm F (u 1) (u 2) (u 0))) :=
      d.trans (ofThin_deg z)
    exact br_le (f.trans (((unitTensor.mono F hp).right _).trans
      ((Deg.one _).trans (Deg.one _))))
  have b := (mm_multiply F (u 1) (u 2) (u 0) (squarePadding B s) (squarePadding B s) (squarePadding B s)).trans
    (mm_crop F (h 1) (h 2) (h 0))
  have r : (br (square F N):ℝ) ≤
      C*(2:ℝ)^(horizon N)*br (square F (squarePadding B s)) := by
    exact_mod_cast b.mono.trans ((br_prod _ _).trans (Nat.mul_le_mul_right _ e))
  apply r.trans
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (horizon_cost hn hw) (Nat.cast_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

end
end BorderRank.Steering
