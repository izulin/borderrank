import BorderRank.SteeringMartingaleRectangle
import BorderRank.SteeringUniform

/-! Terminal conversion for a prescribed direction in Appendix F. -/
noncomputable section
namespace BorderRank.Steering
open Real GoodPath.Shape
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000

def steps (W : ℝ) := ⌈(W+log W/2)/log 2⌉₊
def length (g : Direction) (W : ℝ) (i : Fin 3) :=
  ⌈exp (side g.z i * W)⌉₊

theorem steps_estimate {W s : ℝ} (hw : 1 ≤ W) (hs : 1 ≤ s) :
    W ≤ steps W * log 2 ∧
    W - s - 1 ≤ Phase.paid (steps W * log 2) s ∧
    (2:ℝ)^steps W ≤ 2 * exp W * √W := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hp' : 0 < W := by linarith
  have ht := log_nonneg hw
  have l : W+log W/2 ≤ steps W * log 2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have u : steps W * log 2 < W+log W/2+log 2 := by
    have a := (lt_div_iff₀ hp).mp (show (steps W:ℝ)-1 < (W+log W/2)/log 2 by
      unfold steps
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ (W+log W/2)/log 2 by positivity)])
    linarith
  refine ⟨by linarith,?_,?_⟩
  · have z := log_le_log (by linarith : 0 < steps W * log 2)
      (by linarith [Clock.logtwo.2, log_le_sub_one_of_pos hp'] : steps W * log 2 ≤ 4*W)
    rw [log_mul (by norm_num) hp'.ne',show log 4 = 2*log 2 by
      rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]; ring] at z
    unfold Phase.paid
    linarith [log_nonneg hs,Clock.logtwo.2]
  have h := (exp_lt_exp.mpr u).le
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2), exp_add,exp_add,
    exp_log (by norm_num : (0:ℝ)<2),show exp (log W/2) = √W by
      rw [sqrt_eq_rpow,rpow_def_of_pos hp'];congr 1;ring] at h
  exact h.trans_eq (by ring)

theorem reach {B s W x : ℝ} {H K w u : ℕ} (g : Direction) (i : Fin 3)
    (hw : 1 ≤ W) (hs : 1 ≤ s)
    (h : side g.z i * Phase.paid (steps W * log 2) s - B ≤ x)
    (hv : 1 ≤ w) (hx : ⌊exp x⌋₊ ≤ w) (hh : 0 < H) (hk : H ≤ K)
    (hu : w*K ≤ H*u) : length g W i ≤ u * squarePadding B s := by
  have v : w ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [mul_comm]
    exact (Nat.mul_le_mul_left w hk).trans hu
  have a : side g.z i * W ≤ x + (B+s+1) := by
    have k : 0 ≤ side g.z i := by
      have := g.positive (i+1)
      have := g.positive (i+2)
      unfold side
      positivity
    linarith only [h, mul_le_mul_of_nonneg_left (steps_estimate hw hs).2.1 k,
       mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (g.side_le i))
         (by linarith : 0 ≤ s+1)]
  have e : exp x ≤ 2 * (w:ℝ) := by
    have t : (⌊exp x⌋₊:ℝ) ≤ w := by exact_mod_cast hx
    have z : (1:ℝ) ≤ w := by exact_mod_cast hv
    linarith [Nat.lt_floor_add_one (exp x)]
  have b := exp_le_exp.mpr a
  rw [exp_add] at b
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ _ := b
    _ ≤ (2*w:ℝ) * exp (B+s+1) := mul_le_mul_of_nonneg_right e (by positivity)
    _ = (w:ℝ) * (2 * exp (B+s+1)) := by ring
    _ ≤ _ := mul_le_mul (by exact_mod_cast v) (Nat.le_ceil _) (by positivity) (by positivity)

theorem rect_terminal {F : Type u} [Field F] [Infinite F] {B s W : ℝ} {C H K : ℕ}
    (g : Direction) {w a : Sizes} {o : Fin 3}
    (hw : 1 ≤ W) (hs : 1 ≤ s)
    (hh : 4 ≤ H) (hk : H ≤ K) (hv : ∀ i, H^2 ≤ w i)
    (ha : ∀ i, 1 ≤ a i)
    (hx : ∀ i, ∃ x : ℝ, side g.z i * Phase.paid (steps W * log 2) s - B ≤ x ∧ ⌊exp x⌋₊ ≤ w i)
    (d : unitTensor F (C*2^steps W) ⊵ ofThin (station F a w o H K)) :
    (br (mm F (length g W 1) (length g W 2) (length g W 0)):ℝ) ≤
      (2*C*(squarePadding B s:ℝ)^4) * exp W * √W := by
  obtain ⟨m,u,hm,hu,z⟩ := finish F o K hh hv (fun i _ => ha i)
  have h (i) : length g W i ≤ u i * squarePadding B s := by
    obtain ⟨x,lo,hi⟩ := hx i
    exact reach g i hw hs lo ((show 1 ≤ H^2 by nlinarith).trans (hv i)) hi (by omega) hk (hu i)
  have hp : 1 ≤ m := by
    have p : 0 < H^6 := by positivity
    omega
  have e : br (mm F (u 1) (u 2) (u 0)) ≤ C*2^steps W := by
    have f : unitTensor F (C*2^steps W) ⊵ batch m (batch 1 (mm F (u 1) (u 2) (u 0))) :=
      d.trans (ofThin_deg z)
    exact br_le (f.trans (((unitTensor.mono F hp).right _).trans
      ((Deg.one _).trans (Deg.one _))))
  have b := (mm_multiply F (u 1) (u 2) (u 0) (squarePadding B s) (squarePadding B s) (squarePadding B s)).trans
    (mm_crop F (h 1) (h 2) (h 0))
  have r := b.mono.trans ((br_prod _ _).trans (Nat.mul_le_mul e (square_crude F (squarePadding B s))))
  apply (Nat.cast_le (α := ℝ) |>.mpr r).trans
  push_cast
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (steps_estimate hw hs).2.2 (Nat.cast_nonneg _)) (by positivity))
    (le_of_eq (by ring))

end BorderRank.Steering
