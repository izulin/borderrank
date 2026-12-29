import BorderRank.TripodDeadlines

/-! Common integral profiles at every halving boundary. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def meshSlots (M : ℕ) := 3*M^14
def each (M k : ℕ) := M^14*2^k
def profile (M k : ℕ) : Size := fun i => each M k + if i=0 then 1 else 0

def duration (k : ℕ) : ℝ := (k:ℝ)*log 2

def slack (M n : ℕ) : ℝ := (n:ℝ)/meshSlots M

variable {M n k : ℕ}

theorem duration_eq (n k : ℕ) : duration (n+k) = duration n + duration k := by
  unfold duration; push_cast; ring

theorem exponent_time (k : ℕ) : exp (duration k) = (2:ℝ)^k := by
  rw [duration,exp_nat_mul,exp_log (by norm_num)]

theorem time_order : duration n ≤ duration k ↔ n ≤ k := by
  rw [duration,duration,mul_le_mul_iff_left₀ (show 0 < log 2 by linarith [half_lower]),
    Nat.cast_le]

theorem each_cast (M k : ℕ) : (each M k:ℝ) = (M:ℝ)^14*exp (duration k) := by
  simp [each,exponent_time]

theorem each_pos (hm : 1 ≤ M) (k : ℕ) : 0 < each M k := by unfold each; positivity

theorem each_le (M k : ℕ) (i : Leg) : each M k ≤ profile M k i := Nat.le_add_right _ _

theorem profile_sum (M k : ℕ) : profile M k 0 + profile M k 1 + profile M k 2 =
    3*each M k+1 := by simp [profile]; ring

theorem profile_ok (hm : 1 ≤ M) (k : ℕ) : Profile (meshSlots M * 2^k) (profile M k) := by
  refine ⟨fun i => (each_pos hm _).trans_le (each_le _ _ _),?_⟩
  rw [Fin.sum_univ_three,profile_sum,meshSlots,each]
  ring

theorem profile_fit (hm : 1 ≤ M) (n k : ℕ) :
    Fits (2^k) (2^(n-1)*2^k) (2^n*(meshSlots M*2^k)) (meshSlots M*2^k)
      thirds (profile M (n+k)) (profile M k) := by
  refine ⟨?_,profile_ok hm _,?_,?_⟩
  · rw [mul_left_comm,← pow_add]
    exact profile_ok hm _
  · intro i
    refine ⟨M^14*(2^n-1),?_⟩
    rw [profile,profile,each,each,pow_add]
    have h : 1 ≤ (2:ℕ)^n := one_le_pow₀ (by decide)
    conv_lhs => rw [show (2^n) = (2^n-1)+1 by omega]
    ring
  · intro i
    have he : (profile M (n+k) i:ℝ) - profile M k i -
        (((2^n*(meshSlots M*2^k):ℕ):ℝ) - (meshSlots M*2^k:ℕ)) * thirds i = 0 := by
      unfold profile meshSlots each thirds
      push_cast
      rw [pow_add]; ring
    rw [he,abs_zero]
    positivity

theorem slack_bound (hm : 1 ≤ M) (hn : n ≤ M) : slack M n ≤ 1/(M:ℝ)^10 := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  unfold slack meshSlots
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h : (n:ℝ) ≤ (M:ℝ)^4 := (show (n:ℝ) ≤ M by exact_mod_cast hn).trans
    (le_self_pow₀ hm' (by decide))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (M:ℝ)^10 by positivity),
    show 0 ≤ (M:ℝ)^14 by positivity]

theorem slack_nonneg (M n : ℕ) : 0 ≤ slack M n := by unfold slack; positivity

theorem fixed_phase (hm : 400 ≤ M) (hn : 2 ≤ n) (hn' : n ≤ M)
    (k : ℕ) {b : Triple} (hb : total b = 0) (hb' : ‖b‖ ≤ 1/12) :
    ∃ as, Ready (profile M (n+k)) (profile M k) as ∧
      ∀ x, Estimates phaseK (duration n) (slack M n) b x (Move.run as x) := by
  have hp : M ≤ M^14 := le_self_pow₀ (by omega) (by decide)
  exact phase (r:=meshSlots M) (p:=2^k) hn (by unfold meshSlots; omega) (by unfold meshSlots; omega) (by positivity) hb hb'
    (profile_fit (M:=M) (by omega) n k)

theorem big_mesh (hm : 400 ≤ M) :
    phaseK/(M:ℝ)^10 ≤ 1 := by
  have h : (400:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) h 10)
  norm_num [phaseK]

end BorderRank.Tripod.Capped
