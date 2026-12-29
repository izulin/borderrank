import BorderRank.SteeringTerminal
import BorderRank.SteeringCenter

/-! Absolute constants in the passage from surviving states to square ranks. -/
noncomputable section
namespace BorderRank
open Real
universe u
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem square_crude (F : Type u) [Field F] (n : ℕ) :
    br (square F n) ≤ n^4 := by
  obtain ⟨f,t⟩ := exact_expansion (square F n)
  apply (br_le (Deg.exactImage f t)).trans
  simp only [square,mm,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

/-- Uniform in the field. The geometric rank of a tensor over a smaller
base field is computed by extension to an infinite algebraic closure. -/
def SquareUpper (C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Infinite F], ∀ N : ℕ, N₀ ≤ N →
    (br (square F N):ℝ) ≤ C*(N:ℝ)^(9/4:ℝ)*√(log N)

namespace Steering

structure Seed (F : Type u) [Field F] (n C : ℕ) (s B : ℝ) where
  H : ℕ
  K : ℕ
  a : Sizes
  w : Sizes
  o : Fin 3
  primary : 4 ≤ H
  bigger : H ≤ K
  wide : ∀ i, H^2 ≤ w i
  alive : ∀ i, i ≠ o → 1 ≤ a i
  gains : ∀ i, ∃ x : ℝ, 4/9*Phase.paid (n*log 2) s - B ≤ x ∧ ⌊exp x⌋₊ ≤ w i
  formula : unitTensor F (C*2^n) ⊵ ofThin (station F a w o H K)

theorem cutoff (n N : ℕ) (hn : 2^(n+1) ≤ N) : 0 < N ∧ 1 ≤ target N ∧ n ≤ horizon N := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hs := Real.log_le_log (by positivity) (show (2:ℝ)^(n+1) ≤ N by exact_mod_cast hn)
  rw [log_pow] at hs
  push_cast at hs
  have hw : 1 ≤ target N := by
    unfold target
    linarith [Clock.logtwo.1,mul_nonneg (Nat.cast_nonneg n)
      (show 0 ≤ log 2 by linarith [Clock.logtwo.1])]
  refine ⟨hp,hw,?_⟩
  have t := (start_bounds hw).1
  have u := log_nonneg hw
  unfold startTime at t
  have h : n*log 2 ≤ horizon N * log 2 := by
    unfold target at *
    linarith [Clock.logtwo.1]
  exact_mod_cast (mul_le_mul_iff_left₀ (by linarith [Clock.logtwo.1] : 0 < log 2)).mp h

theorem uniform {s B : ℝ} {m C : ℕ} (hs : 1 ≤ s)
    (p : ∀ {F : Type u} [Field F] [Infinite F], ∀ n : ℕ, m ≤ n → Nonempty (Seed F n C s B)) :
    ∃ A : ℝ, 0 < A ∧ ∃ N₀, SquareUpper.{u} A N₀ := by
  refine ⟨1+4*C*(squarePadding B s:ℝ)^4,by positivity,2^(m+1),?_⟩
  intro F _ _ N hN
  obtain ⟨hn,hw,hm⟩ := cutoff m N hN
  obtain ⟨a⟩ := p (F := F) (horizon N) hm
  apply (terminal (B := B) hn hw hs a.primary a.bigger a.wide a.alive a.gains a.formula).trans
  gcongr
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast square_crude F (squarePadding B s))
      (by positivity)) (le_add_of_nonneg_left zero_le_one)
end Steering

theorem dyadic_upper {A : ℝ} {N₀ : ℕ} (ha : 0 < A) (h : SquareUpper.{u} A N₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ i : ℕ, 1 ≤ i → overhead F i 1 ≤ B*√(i:ℝ) := by
  refine ⟨A+(N₀:ℝ)^4,by positivity,?_⟩
  intro F _ _ i hi
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  by_cases hN : N₀ ≤ 2^i
  · have e := h (F := F) (2^i) hN
    rw [dyadic,price_dyadic] at e
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at e
    apply (mul_le_mul_iff_right₀ (exp_pos _)).mp
    apply e.trans
    rw [mul_comm A, mul_assoc]
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact mul_le_of_le_one_right (by positivity) Steering.Clock.logtwo.2
  have z := square_crude F (2^i)
  have he : 1 ≤ exp (rate*i) := one_le_exp_iff.mpr (mul_nonneg rate_pos.le (by positivity))
  rw [overhead,cost_one,Nat.cast_one,one_mul]
  apply le_trans (div_le_self (by positivity) he)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr h1))
  apply le_trans _ (le_add_of_nonneg_left ha.le)
  exact_mod_cast z.trans (Nat.pow_le_pow_left (le_of_not_ge hN) 4)
end BorderRank
