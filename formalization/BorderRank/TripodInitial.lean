import BorderRank.TripodTerminal

/-! Funding all targets by one initial length rounded to the common mesh. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def horizon (J M : ℕ) : ℝ := 8*M+rate*J
def required (C Λ P : ℝ) (a : ℕ) := 2*C*a*exp Λ*P

def normalizer (M : ℕ) (d : ℝ) (H : ℕ → ℝ) (S : Finset ℕ) :=
  √(M*logarithm (d^2) M / mass S H)

variable {B₀ C d B Λ α P : ℝ} {J M k a n : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}

theorem Kept.normalizer_ge (s : Kept B₀ C d J M H S) :
    1 ≤ normalizer M d H S := by
  unfold normalizer
  rw [one_le_sqrt,one_le_div (show 0 < mass S H by linarith [s.floor])]
  exact (mass_cap s.sub s.costs).trans
    (le_mul_of_one_le_right (by positivity) (log_floor s.base s.scale s.large))

theorem Kept.normalizer_cancel (s : Kept B₀ C d J M H S) :
    √(mass S H / (M*logarithm (d^2) M)) * normalizer M d H S = 1 := by
  have hp : 0 < mass S H := by linarith [s.floor]
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := s.many; omega)
  have hl : 0 < logarithm (d^2) M := by linarith [log_floor s.base s.scale s.large]
  unfold normalizer
  rw [← Real.sqrt_mul (by positivity),div_mul_div_cancel₀ (by positivity),div_self hp.ne',
    Real.sqrt_one]

theorem Kept.normalizer_sq (s : Kept B₀ C d J M H S) :
    mass S H * normalizer M d H S^2 = M*logarithm (d^2) M := by
  have hp : 0 < mass S H := by linarith [s.floor]
  have hl : 0 < logarithm (d^2) M := by linarith [log_floor s.base s.scale s.large]
  rw [normalizer,Real.sq_sqrt (by positivity)]
  field_simp

theorem horizon_ge (J M : ℕ) : 8*(M:ℝ) ≤ horizon J M :=
  le_add_of_nonneg_right (mul_nonneg rate_pos.le (Nat.cast_nonneg _))

theorem horizon_bounds (hm : 400 ≤ M) (J : ℕ) :
    4*√(M:ℝ) ≤ horizon J M-5 ∧ 14*log M ≤ horizon J M := by
  have h₀ := horizon_ge J M
  have hm' : (400:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  have hs : 20 ≤ √(M:ℝ) := by
    rw [le_sqrt (by norm_num) hp.le]
    linarith
  have he : log M = 2*log √(M:ℝ) := by
    have := log_pow (√(M:ℝ)) 2
    rw [sq_sqrt hp.le] at this
    simpa using this
  have h₁ : 20*√(M:ℝ) ≤ M := by
    linarith only [sq_sqrt hp.le,mul_le_mul_of_nonneg_right hs (sqrt_nonneg (M:ℝ))]
  constructor <;> linarith only [h₀,hm',he,h₁,log_le_sub_one_of_pos (sqrt_pos.mpr hp)]

theorem target_level (hm : 400 ≤ M) (ha : 1 ≤ a) (hc : 1 ≤ C) (hp : 1 ≤ P)
    (J : ℕ) :
    ∃ k, required C (horizon J M) P a ≤ each M k ∧
      (each M k:ℝ) ≤ 2*required C (horizon J M) P a ∧
      horizon J M ≤ 14*log M + duration k := by
  let N := required C (horizon J M) P a
  have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hc' := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*C) ha'
  have he : exp (horizon J M) ≤ N := by
    apply (le_mul_of_one_le_left (exp_pos _).le hc').trans
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (exp_pos _).le) hp
  have h₀ := (horizon_bounds hm J).2
  have hn := (exp_pos _).trans_le he
  have hex : horizon J M ≤ log N := by
    rw [← exp_le_exp,exp_log hn]
    exact he
  let k := ⌈(log N - 14*log M) / log 2⌉₊
  have h₂ : 0 < log 2 := by linarith [half_lower]
  have hlow : log N - 14*log M ≤ (k:ℝ)*log 2 := (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hhigh : (k:ℝ)*log 2 < log N - 14*log M + log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ log N-14*log M by linarith) h₂.le)
    change (k:ℝ)*_ < _
    exact (mul_lt_mul_of_pos_right h h₂).trans_eq (by rw [add_mul,div_mul_cancel₀ _ h₂.ne',one_mul])
  have hk : (each M k:ℝ) = exp (14*log M + duration k) := by
    rw [each_cast,exp_add,← show ((14:ℕ):ℝ)=14 by norm_num,exp_nat_mul,exp_log hM]
  refine ⟨k,?_,?_,by unfold duration; linarith⟩
  · change N ≤ _
    rw [hk,← log_le_log_iff hn (exp_pos _),log_exp,duration]
    linarith
  · change _ ≤ 2*N
    rw [hk,← log_le_log_iff (exp_pos _) (by positivity),log_mul (by norm_num) hn.ne',log_exp,duration]
    linarith

theorem initial_bound (s : Kept B₀ C d J M H S) (hB : 1024*C^2*(exp 5)^2 ≤ B)
    (hk : (each M k:ℝ) ≤ 2*required C Λ (normalizer M d H S) a) :
    mass (Ico J (J+M)) H * ((3*each M k+1:ℕ):ℝ)^2 ≤
      B * (a * exp (Λ-5))^2 * M * logarithm (d^2) M := by
  have hm : 1 ≤ M := by have := s.many; omega
  have he : (1:ℝ) ≤ each M k := by exact_mod_cast (each_pos hm k)
  have hl : 0 < logarithm (d^2) M := by linarith [log_floor s.base s.scale s.large]
  have hs : ((3*each M k+1:ℕ):ℝ) ≤ 8*required C Λ (normalizer M d H S) a := by
    push_cast
    linarith only [hk,he]
  apply (mul_le_mul s.retained (pow_le_pow_left₀ (by positivity) hs 2) (sq_nonneg _)
    (by linarith [s.floor] : 0 ≤ 4*mass S H)).trans
  calc
    _ = 1024*C^2*(exp 5)^2 * (a * exp (Λ-5))^2 * M * logarithm (d^2) M := by
      unfold required
      rw [show exp Λ = exp (Λ-5)*exp 5 by rw [← exp_add,sub_add_cancel]]
      linear_combination 1024*C^2*a^2*exp (Λ-5)^2*exp 5^2*s.normalizer_sq
    _ ≤ _ := by gcongr

end BorderRank.Tripod.Capped
