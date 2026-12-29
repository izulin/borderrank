import BorderRank.SteeringMartingaleSchedule
import BorderRank.DensityCrop

/-! Integer stages, phases, and polynomial length in Appendix F.
The nominal phase length is a power of two within a factor two of R^(4/5). -/
noncomputable section
namespace BorderRank.Steering.Clock
open Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

def R (k : ℕ) := 2^k
def duration (k : ℕ) := 2^(4*k/5)
def root (u : ℕ) := ((u:ℝ)*log 2)^((1:ℝ)/5)
def mesh (D : ℕ) := 2^(Nat.clog 2 (D^6))
def M (k u : ℕ) := (2^(2*k)-1)*2^(u-2202*k)
def unit (k u D : ℕ) := M k u / (2*mesh D)

variable {k u v D : ℕ}

theorem large (hk : 200 ≤ k) : 10000*k ≤ R k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => unfold R at *; rw [pow_succ]; omega

theorem duration_bounds (k : ℕ) :
    duration k ^ 5 ≤ R k ^ 4 ∧ R k ^ 4 ≤ 16 * duration k ^ 5 := by
  unfold duration R
  simp only [← pow_mul]
  rw [show (16:ℕ) = 2^4 by decide,← pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem logtwo : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at l
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

theorem root_pow (u : ℕ) : root u ^ 5 = u*log 2 := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_nonneg (u : ℕ) : 0 ≤ root u := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold root
  positivity

theorem phase (hk : 200 ≤ k) (hu : u ≤ 4*R k) (hv : R k ≤ v)
    (a : v + duration k ≤ u) (b : u ≤ v + 2*duration k) :
    Phase.Step 64 (root u) (root v) := by
  have dur : 2*duration k ≤ R k := by
    unfold duration R
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rv : 2 ≤ v := by have := large hk; omega
  have rv' : (2:ℝ) ≤ v := by exact_mod_cast rv
  have hv' : (R k:ℝ) ≤ v := by exact_mod_cast hv
  have a' : (v:ℝ) + duration k ≤ u := by exact_mod_cast a
  have b' : (u:ℝ) ≤ v + 2*(duration k:ℝ) := by exact_mod_cast b
  have c' : (u:ℝ) ≤ 2*v := by exact_mod_cast (show u ≤ 2*v by omega)
  have d' : (v:ℝ) ≤ 4*R k := by exact_mod_cast (show v ≤ 4*R k by omega)
  have e : 0 < log 2 := log_pos (by norm_num)
  have x : (R k:ℝ)/2 ≤ (root v)^5 := by rw [root_pow]; nlinarith [logtwo.1]
  have y : root v ^ 5 ≤ 4*R k := by rw [root_pow]; nlinarith [logtwo.2]
  have w : (duration k:ℝ)^5 ≤ (R k:ℝ)^4 := by exact_mod_cast (duration_bounds k).1
  have z : (R k:ℝ)^4 ≤ 16*(duration k:ℝ)^5 := by exact_mod_cast (duration_bounds k).2
  have h1 : (duration k:ℝ) ≤ 2*root v ^ 4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by have := root_nonneg v; positivity)
    have d := pow_le_pow_left₀ (by positivity) x 4
    linarith [pow_nonneg (root_nonneg v) 20]
  have h2 : root v ^ 4 ≤ 8*(duration k:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    have d := pow_le_pow_left₀ (pow_nonneg (root_nonneg v) _) y 4
    linarith [show (0:ℝ) ≤ (duration k:ℝ)^5 by positivity]
  have dt : (duration k:ℝ)/2 ≤ (u:ℝ)*log 2-v*log 2 := by
    nlinarith [logtwo.1]
  have du : (u:ℝ)*log 2-v*log 2 ≤ 2*duration k := by
    nlinarith [logtwo.2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (root_nonneg v)
    rw [root_pow]; nlinarith [logtwo.1]
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (root_nonneg u)
    rw [root_pow,root_pow]; linarith [(Nat.cast_nonneg (α := ℝ) (duration k))]
  · rw [root_pow,root_pow]; nlinarith
  · rw [root_pow,root_pow]; linarith [(Nat.cast_nonneg (α := ℝ) (duration k))]
  · rw [root_pow,root_pow]; linarith [pow_nonneg (root_nonneg v) 4]

inductive Phases (k : ℕ) : ℕ → Prop where
  | stop : Phases k (R k)
  | step {u v : ℕ} : Phase.Step 64 (root u) (root v) → v + duration k ≤ u →
      u ≤ v + 2*duration k → Phases k v → Phases k u

theorem partition {u : ℕ} (hk : 200 ≤ k) (hl : R k + duration k ≤ u) (hu : u ≤ 4*R k) :
    Phases k u := by
  by_cases t : u ≤ R k + 2*duration k
  · exact .step (phase hk hu le_rfl hl t) hl t .stop
  have hd : 0 < duration k := by unfold duration; positivity
  let v := u - duration k
  have lo : R k + duration k ≤ v := by unfold v; omega
  have l : v + duration k ≤ u := by unfold v; omega
  have h : u ≤ v + 2*duration k := by unfold v; omega
  exact .step (phase hk hu (by omega) l h) l h (partition hk lo (by omega))
termination_by u
decreasing_by omega

end BorderRank.Steering.Clock
