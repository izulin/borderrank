import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The price coordinate of the polynomial steering rule in Appendices C and F.
We use unwhitened coordinates. If the paper's displacement is ξ, our displacement
is y = L⁻¹ Σ^(1/2) ξ. Hence y = -2 s d when b = -ξ / s. Working with the
original three coordinates lets us compute the trace without diagonalization.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real Finset

abbrev Triple := Fin 3 → ℝ

/-- Normalized log sides. Each pair of endpoint probabilities gives a wire. -/
def side (z : Triple) : Triple := fun i => 4 * z (i + 1) * z (i + 2)

/-- Supporting price on the three wires. -/
def prices (z : Triple) : Triple := fun i => (1 - 2 * z i) / side z i

def dot (p x : Triple) : ℝ := p 0 * x 0 + p 1 * x 1 + p 2 * x 2

/-- Negative price of the quadratic gain. -/
def quad (p y : Triple) : ℝ :=
  -4 * (p 0 * (y 1 * y 2) + p 1 * (y 2 * y 0) + p 2 * (y 0 * y 1))

theorem price_normalized (z : Triple) (hz : ∀ i, 0 < z i)
    (ht : z 0 + z 1 + z 2 = 1) : dot (prices z) (side z) = 1 := by
  have cancel (i : Fin 3) : prices z i * side z i = 1 - 2 * z i := by
    have h : 0 < side z i := mul_pos (mul_pos (by norm_num) (hz _)) (hz _)
    exact div_mul_cancel₀ _ h.ne'
  unfold dot
  rw [cancel, cancel, cancel]
  linarith

theorem quad_neg_price (p x : Triple) : quad p x = -dot p (side x) := by
  change quad p x = -(p 0 * (4 * x 1 * x 2) + p 1 * (4 * x 2 * x 0) +
    p 2 * (4 * x 0 * x 1))
  unfold quad
  ring

def average {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) : ℝ := ∑ i, μ i * f i

/-- Only the three off-diagonal second moments enter the price. -/
theorem average_quad {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (p : Triple)
    (v : Ω → Triple) :
    average μ (fun i => quad p (v i)) =
      -4 * (p 0 * average μ (fun i => v i 1 * v i 2) +
        p 1 * average μ (fun i => v i 2 * v i 0) +
        p 2 * average μ (fun i => v i 0 * v i 1)) := by
  simp only [average, quad, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  ring

/-- Covariance t V_z yields expected quadratic charge t. With t = 1 this
is the trace-one identity, and t = 2h is the contribution in a phase. -/
theorem trace_one {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (z : Triple)
    (hz : ∀ i, 0 < z i) (ht : z 0 + z 1 + z 2 = 1)
    (v : Ω → Triple) (t : ℝ)
    (hm : ∀ i j : Fin 3, i ≠ j →
      average μ (fun k => v k i * v k j) = -t * (z i * z j)) :
    average μ (fun k => quad (prices z) (v k)) = t := by
  rw [average_quad, hm 1 2 (by decide), hm 2 0 (by decide), hm 0 1 (by decide)]
  calc
    _ = -(t * quad (prices z) z) := by unfold quad; ring
    _ = t := by rw [quad_neg_price, price_normalized z hz ht]; ring

/-- The off-diagonal moment identity holds for a centered categorical draw. -/
theorem centered_draw (z : Triple) (ht : z 0 + z 1 + z 2 = 1)
    (i j : Fin 3) (hne : i ≠ j) :
    average z (fun k => ((if k = i then 1 else 0) - z i) *
      ((if k = j then 1 else 0) - z j)) = -1 * (z i * z j) := by
  have hs : ∑ k, z k = 1 := by simpa [Fin.sum_univ_three] using ht
  unfold average
  calc
    _ = ∑ k, ((z k * (z i * z j) - (if k = i then z k * z j else 0)) -
        (if k = j then z k * z i else 0)) := by
      refine sum_congr rfl ?_
      intro k _
      dsimp only
      split_ifs with h h' <;> first | exact (hne (h.symm.trans h')).elim | ring
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hs]; simp; ring

/-- The two allocation components of one phase have the same endpoint
polynomial lengths as unbiased splitting. Here r is the remaining fraction. -/
theorem halving_balance (z d r : ℝ) :
    (1 / 2 : ℝ) * (z - (1 - 2 * r) * d) + (1 / 2 - r) * (z + d) =
      (1 - r) * z := by ring

def potential (p y : Triple) (s : ℝ) : ℝ := quad p y / (4 * s)

/-- Price change including the term linear in the noise from the gain law. -/
def priceChange (p d e : Triple) (h : ℝ) : ℝ :=
  -h * quad p d - (quad p (d + e) - quad p d - quad p e) / 2

/-- Remaining-time correction cancels the linear term in the price change.
This is equation (correction) in Appendix F, for one realized noise vector. -/
theorem potential_step (p d e : Triple) {s t : ℝ} (_hs : 0 < s) (ht : 0 < t) :
    potential p (fun i => -2 * t * d i + e i) t -
      potential p (fun i => -2 * s * d i) s - priceChange p d e (s-t) =
      quad p e / (4 * t) := by
  simp only [potential, priceChange, quad, Pi.add_apply]
  field_simp
  ring

theorem normalized_step (d e s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (-2 * t * d + e) / t = (-2 * s * d) / s + e / t := by
  field_simp [hs.ne', ht.ne']

/-- The logarithmic charge is bracketed with an explicit quadratic remainder. -/
theorem log_charge {s t : ℝ} (ht : 0 < t) (h : t ≤ s) :
    0 ≤ (s-t) / (2*t) - (log s - log t) / 2 ∧
    (s-t) / (2*t) - (log s - log t) / 2 ≤ ((s-t)/t)^2 / 2 := by
  have hs := ht.trans_le h
  have hup := log_le_sub_one_of_pos (div_pos hs ht)
  have hlo := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div hs.ne' ht.ne'] at hup
  rw [log_div ht.ne' hs.ne'] at hlo
  constructor
  · rw [show (s-t) / (2*t) = (s/t-1)/2 by field_simp]
    linarith
  · calc
      _ ≤ (s-t) / (2*t) + (t/s-1)/2 := by linarith
      _ = ((s-t)/t)^2 / 2 * (t/s) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hs).mpr h)

end BorderRank.Steering
