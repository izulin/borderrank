import BorderRank.SteeringMartingaleBudget
import BorderRank.SteeringMartingaleHalving

/-!
# Paying for target discrepancy at each move

The potential θ L(Y,O+v) stores the discrepancy Y of the prescribed
targets. Subtract it from the path error. A change of mesh costs
O(n⁻²). An actual reset costs O(n⁻¹), and occurs with probability at
most 1/n. This handles the output changes without a Poisson comparison.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Move
open Real

def bit (r : Bool) : ℝ := if r then 1 else 0

def offset (v : Triple) (t : ℝ) (x : Tracked) :=
  x.pos.gain - gain v (x.M - unit x.pos.out + t • v)

def adjusted (v Y : Triple) (t θ : ℝ) (x : Tracked) :=
  offset v t x - θ • gain Y (unit x.pos.out + v)

theorem gain_unit (a : Move) (x : Position) :
    gain (unit a.target) (unit x.out) = (2:ℝ) • mask a x := by
  unfold gain unit mask
  generalize a.target = j
  generalize x.out = k
  funext i
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [active,Fin.reduceAdd]

theorem track_unit (a : Move) (x : Tracked) (r : Bool) :
    unit (a.track x r).pos.out = unit x.pos.out + bit r • direction a x.pos := by
  funext i
  cases r <;> simp [track,advance,bit,direction]

theorem track_offset (a : Move) (x : Tracked) (r : Bool) (v : Triple) (t : ℝ) :
    offset v (t+a.time) (a.track x r) - offset v t x =
      (a.time - bit r*a.time/2) • gain (unit a.target) (unit x.pos.out) -
        gain v ((-a.θ) • direction a x.pos + a.time • v) := by
  rw [gain_unit]
  unfold offset
  rw [track_unit]
  funext i
  cases r <;> simp only [track,gain_eq,gain,bit,Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem adjusted_step (a : Move) (x : Tracked) (r : Bool) (v Y w : Triple) (t φ : ℝ) :
    let O := unit x.pos.out
    let α := unit a.target
    let Y' := Y+(α-w)
    adjusted v Y' (t+a.time) φ (a.track x r) - adjusted v Y t a.θ x =
      (a.θ-φ) • gain Y' (O+v) -
      φ • gain Y' (bit r • direction a x.pos) +
      a.θ • gain (w-v) (O+v) +
      (a.time-a.θ) • (gain α O - gain v v) -
      (bit r*a.time/2) • gain α O := by
  dsimp only
  unfold adjusted
  rw [sub_sub_sub_comm,track_offset,track_unit]
  funext i
  simp only [gain,direction,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bit_nonneg (r : Bool) : 0 ≤ bit r := by cases r <;> norm_num [bit]

theorem bit_le (r : Bool) : bit r ≤ 1 := by cases r <;> norm_num [bit]

theorem dir_norm (a : Move) (x : Position) : ‖a.direction x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (a.dir_le x)

theorem adjusted_bound {a : Move} {φ β t : ℝ} {v Y w : Triple}
    (hφ : 0 ≤ φ) (hβ : φ ≤ β) (hτ : a.time ≤ β)
    (hstep : |a.θ-φ| ≤ β^2) (hv : ‖v‖ ≤ 1) (hY : ‖Y+(unit a.target-w)‖ ≤ 14)
    (x : Tracked) (r : Bool) :
    ‖adjusted v (Y+(unit a.target-w)) (t+a.time) φ (a.track x r)
      - adjusted v Y t a.θ x‖ ≤ 120*β^2 + 8*β*‖w-v‖ + 58*β*bit r := by
  let Y' := Y+(unit a.target-w)
  let O := unit x.pos.out
  let α := unit a.target
  have hβ' := hφ.trans hβ
  have h₁ : ‖O+v‖ ≤ 2 := by
    apply le_trans (norm_add_le _ _)
    linarith only [hv,unit_le x.pos.out,show O = unit x.pos.out from rfl]
  have h₂ : ‖gain α O‖ ≤ 4 := by
    apply le_trans (gain_le _ _)
    exact (mul_le_of_le_one_right (by positivity) (unit_le x.pos.out)).trans
      (mul_le_of_le_one_right (by norm_num) (unit_le a.target))
  have h₃ : ‖gain v v‖ ≤ 4 := by
    apply le_trans (gain_le _ _)
    exact (mul_le_of_le_one_right (by positivity) hv).trans
      (mul_le_of_le_one_right (by norm_num) hv)
  have hfirst : ‖(a.θ-φ) • gain Y' (O+v)‖ ≤ 112*β^2 := by
    rw [norm_smul,Real.norm_eq_abs]
    apply le_trans (mul_le_mul hstep (gain_le _ _) (norm_nonneg _) (sq_nonneg _))
    rw [mul_comm 112]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 4))
        h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)) (sq_nonneg _)
  have hsecond : ‖φ • gain Y' (bit r • direction a x.pos)‖ ≤ 56*β*bit r := by
    rw [norm_smul,norm_of_nonneg hφ]
    apply le_trans (mul_le_mul hβ (gain_le _ _) (norm_nonneg _) hβ')
    have h₄ : ‖bit r • direction a x.pos‖ ≤ bit r := by
      rw [norm_smul,norm_of_nonneg (bit_nonneg r)]
      exact mul_le_of_le_one_right (bit_nonneg _) (dir_norm _ _)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 4))
      h₄ (norm_nonneg _) (by norm_num)) hβ']
  have hthird : ‖a.θ • gain (w-v) (O+v)‖ ≤ 8*β*‖w-v‖ := by
    rw [norm_smul,norm_of_nonneg a.lo]
    apply le_trans (mul_le_mul (a.time_ge.trans hτ) (gain_le _ _) (norm_nonneg _) hβ')
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ β*‖w-v‖ by positivity)]
  have hfourth : ‖(a.time-a.θ) • (gain α O-gain v v)‖ ≤ 8*β^2 := by
    rw [norm_smul,norm_of_nonneg (sub_nonneg.mpr a.time_ge),mul_comm 8]
    exact mul_le_mul (a.time_error.trans (pow_le_pow_left₀ a.time_nonneg hτ 2))
      ((norm_sub_le _ _).trans (by linarith only [h₂,h₃])) (norm_nonneg _) (sq_nonneg _)
  have hfifth : ‖(bit r*a.time/2) • gain α O‖ ≤ 2*β*bit r := by
    have hb := bit_nonneg r
    have ht := a.time_nonneg
    rw [norm_smul,norm_of_nonneg (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hτ hb]
  rw [adjusted_step]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (norm_add_le _ _) hfifth)
  apply le_trans (add_le_add (add_le_add (norm_add_le _ _) hfourth) le_rfl)
  apply le_trans (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) hthird) le_rfl) le_rfl)
  linarith only [hfirst,hsecond]

end BorderRank.Steering.Move
