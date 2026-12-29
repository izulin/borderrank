import BorderRank.TripodWidth
import BorderRank.WidthCover
import BorderRank.SteeringClock

/-! Theorem 4.4. Positive Lebesgue outer measure suffices. -/
namespace BorderRank
open MeasureTheory Real Set Tripod Width
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] [Infinite K]

def widthPrice (N : ℕ) (β : ℝ) := (N:ℝ)^((1+2*β)^2/(4*β))
def widthRank (K : Type u) [Field K] (N : ℕ) (β : ℝ) :=
  br (mm K N N ⌈(N:ℝ)^β⌉₊)

theorem common_width (G : Geometry K) {U : Set ℝ} {F : ℕ → ℝ}
    (hu : volume U ≠ 0) (pu : ∀ β ∈ U, 1/2 < β) (hf : ∀ N, 0 ≤ F N)
    (h : ∀ β ∈ U, ∃ A : ℝ, ∃ m : ℕ, ∀ N : ℕ, m ≤ N →
      (widthRank K N β:ℝ) ≤ widthPrice N β * (A*F N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ N : ℕ, m ≤ N → c*√(log N) ≤ F N := by
  let p (β : ℝ) (m : ℕ) :=
    ∀ N : ℕ, m ≤ N → (widthRank K N β:ℝ) ≤ widthPrice N β * (m*F N)
  have z (β) (u : β ∈ U) : 1/2 < β ∧ ∃ m : ℕ, ∀ l : ℕ, m ≤ l → p β l := by
    obtain ⟨A,m,t⟩ := h β u
    refine ⟨pu β u,max m ⌈A⌉₊,?_⟩
    intro l hl N hn
    apply (t N (by omega)).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil A).trans (Nat.cast_le.mpr (by omega))) (hf N))
      (by unfold widthPrice;positivity)
  obtain ⟨m,hm,V,hv,hsub,small⟩ := uniform_subset hu z
  have l : (2:ℝ) ≤ m := by exact_mod_cast hm
  have pm : 0 < (m:ℝ) := by positivity
  obtain ⟨L,C,pl,pc,e⟩ := Sharing.width_local.{u} m l
  let D := ((m:ℝ)+1)*(2*C*m*L)
  have pd : 0 < D := by unfold D;positivity
  refine ⟨volume.real V/D,by positivity,max 4 m,?_⟩
  intro N hn
  have ht : 1 ≤ log N := by
    have q := log_le_log (by norm_num) (show (2:ℝ)*2 ≤ N by exact_mod_cast (show 2*2 ≤ N by omega))
    rw [log_mul (by norm_num) (by norm_num)] at q
    linarith [Steering.Clock.logtwo.1]
  have t := one_le_sqrt.mpr ht
  have po : 0 < log N := by linarith
  have hp := hf N
  have cap : Local V (L/log N) (√(log N)) (C*(m*F N)) := by
    intro n β mem diam gap
    cases n with
    | zero => simp only [Nat.cast_zero];positivity
    | succ k =>
      exact e G N (β 0) (m*F N) β (by omega) (hsub (mem 0))
        (fun i => hsub (mem i)) (fun i => diam i 0) gap (by positivity)
        (fun i => small (β i) (mem i) N (by omega))
  have sub : V ⊆ Icc 0 (m:ℝ) := fun β b => ⟨le_trans (by positivity) (hsub b).1,(hsub b).2⟩
  have a := Width.cover pm.le (by positivity) t (by positivity) sub cap
  rw [div_mul_eq_mul_div,div_le_iff₀ pd]
  refine (mul_le_mul_of_nonneg_right a (sqrt_nonneg _)).trans (le_of_eq ?_)
  unfold D
  field_simp
  rw [sq_sqrt po.le,mul_comm]

end
end BorderRank
