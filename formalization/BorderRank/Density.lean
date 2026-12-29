import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional sizes in the square and fixed-shape estimates

Here `H j r` is the overhead per output for a batch of size `r` at binary
log side `j`.  We use a common bound `E j` on the weighted squared
reciprocal costs, so the exceptional set is independent of the batch.
The variables `j` and `r` start at 1. All constants below are explicit.
-/
namespace BorderRank.Density
open Finset
open scoped Classical

noncomputable section

/-- The one-sided moment hypothesis used for exceptional-size estimates. -/
def Moment (E : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Icc 1 M, E j ≤ C * Real.log (2 + (M : ℝ))

/-- Uniform domination suffices, with no choice of maximizing batch required. -/
def Controls (E : ℕ → ℝ) (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ j r : ℕ, 1 ≤ j → 1 ≤ r →
    0 < H j r ∧ 1 / ((1 + Real.log r) * H j r ^ 2) ≤ E j

def Good (H : ℕ → ℕ → ℝ) (j : ℕ) (L : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → Real.sqrt j ≤ L * Real.sqrt (1 + Real.log r) * H j r

def loss (j : ℕ) : ℝ := 2 + Real.log j

variable {H : ℕ → ℕ → ℝ} {E : ℕ → ℝ} {C L : ℝ} {j M : ℕ}

theorem loss_ge_two (hj : 1 ≤ j) : 2 ≤ loss j := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold loss
  linarith [Real.log_nonneg h]

theorem Controls.nonneg (h : Controls E H) (hj : 1 ≤ j) : 0 ≤ E j := by
  obtain ⟨_,hE⟩ := h j 1 hj le_rfl
  simp only [Nat.cast_one, Real.log_one, add_zero, one_mul] at hE
  exact le_trans (by positivity) hE

theorem Controls.good (h : Controls E H) (hj : 1 ≤ j)
    (hL : 0 ≤ L) (he : E j * j ≤ L^2) : Good H j L := by
  intro r hr
  obtain ⟨hp, hE⟩ := h j r hj hr
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hp' : 0 < (1 + Real.log r) * H j r ^ 2 := by positivity
  have hl := (div_le_iff₀ hp').mp hE
  have hsq : (j : ℝ) ≤ (L * Real.sqrt (1 + Real.log r) * H j r)^2 := by
    calc
      (j : ℝ) = 1 * j := (one_mul _).symm
      _ ≤ E j * ((1 + Real.log r) * H j r ^ 2) * j :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = (E j * j) * ((1 + Real.log r) * H j r ^ 2) := by ring
      _ ≤ L^2 * ((1 + Real.log r) * H j r ^ 2) := mul_le_mul_of_nonneg_right he hp'.le
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

theorem log_le_loss (hM : 1 ≤ M) : Real.log (2 + (M : ℝ)) ≤ loss M := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0 : ℝ) < M := by linarith
  calc
    _ ≤ Real.log (3 * M) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 3 + Real.log M := Real.log_mul (by norm_num) hp.ne'
    _ ≤ loss M := by
      unfold loss
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

/-- The function `(2 + log x)^2 / x` decreases on `[1,∞)`.
This avoids adding separate exceptional sets for the dyadic blocks. -/
theorem loss_sq_div (hj : 1 ≤ j) (hjm : j ≤ M) :
    loss M ^ 2 / M ≤ loss j ^ 2 / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjm' : (j : ℝ) ≤ M := by exact_mod_cast hjm
  have hm : (0 : ℝ) < M := hj'.trans_le hjm'
  have hq : 1 ≤ Real.sqrt ((M : ℝ) / j) := by
    have hs := Real.sqrt_le_sqrt ((le_div_iff₀ hj').mpr (by simpa using hjm' :
      (1:ℝ) * j ≤ M))
    simpa using hs
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt ((M : ℝ) / j) by positivity)
  rw [Real.log_sqrt (by positivity), Real.log_div hm.ne' hj'.ne'] at hlog
  have h₁ := mul_le_mul_of_nonneg_left hq
    (Real.log_nonneg (show (1:ℝ) ≤ j by exact_mod_cast hj))
  have h₂ : loss M ≤ loss j * Real.sqrt ((M : ℝ) / j) := by
    unfold loss
    linarith
  have h₃ := pow_le_pow_left₀ (le_trans (by norm_num) (loss_ge_two (hj.trans hjm))) h₂ 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h₃
  rw [div_le_iff₀ hm]
  convert h₃ using 1
  ring

/-- The same exceptional set works at every cutoff, including non-powers of two. -/
theorem natural_exception_bound (h : Controls E H) (hc : 0 < C) (hs : Moment E C)
    (hM : 1 ≤ M) :
    ((Icc 1 M).filter (fun j => ¬ Good H j (loss j))).card ≤
       C * (M : ℝ) / loss M := by
  let s := (Icc 1 M).filter (fun j => ¬ Good H j (loss j))
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlm : 0 < loss M := by linarith [loss_ge_two hM]
  have hbad : ∀ j ∈ s, loss M ^ 2 / M ≤ E j := by
    intro j hj
    obtain ⟨hjI, hbad⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hjI
    refine (loss_sq_div h1 h2).trans ?_
    rw [div_le_iff₀ (show (0:ℝ) < j by exact_mod_cast h1)]
    exact le_of_not_ge (fun hg => hbad (h.good h1 (by linarith [loss_ge_two h1]) hg))
  have hsum : (s.card : ℝ) * (loss M ^ 2 / M) ≤ C * loss M := by
    calc
      _ = ∑ _j ∈ s, (loss M ^ 2 / M) := by simp
      _ ≤ ∑ j ∈ s, E j := sum_le_sum hbad
      _ ≤ ∑ j ∈ Icc 1 M, E j := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun j hj _ => h.nonneg (mem_Icc.mp hj).1)
      _ ≤ C * Real.log (2 + (M:ℝ)) := hs M hM
      _ ≤ C * loss M := mul_le_mul_of_nonneg_left (log_le_loss hM) hc.le
  change (s.card : ℝ) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hM'] at hsum
  rw [le_div_iff₀ hlm]
  apply le_of_mul_le_mul_right _ hlm
  nlinarith only [hsum]

/-- The harmonic weight of all failing indices is controlled directly. -/
theorem harmonic_exception_bound (h : Controls E H) (hs : Moment E C)
    (hL : 0 < L) (hM : 1 ≤ M) :
    ∑ j ∈ (Icc 1 M).filter (fun j => ¬ Good H j L), 1 / (j:ℝ)
      ≤ C * Real.log (2 + M) / L^2 := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (b := ∑ j ∈ (Icc 1 M).filter (fun j => ¬ Good H j L), E j)
    (sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨hjI,hb⟩ := mem_filter.mp hj
    have h1 := (mem_Icc.mp hjI).1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (show (0:ℝ) < j by exact_mod_cast h1)]
    exact le_of_not_ge (fun hg => hb (h.good h1 hL.le hg))
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j hj _ => h.nonneg (mem_Icc.mp hj).1)).trans (hs M hM)

/-- A fixed integer j receives a total weight at most 2/j when counting
its participation in all dyadic prefixes. The last summand pays for the tail. -/
theorem dyadic_weight (hj : 1 ≤ j) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (if j ≤ 2^k then 1 / (2:ℝ)^k else 0) ≤ 2 / (j:ℝ) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  suffices h : ∑ k ∈ Icc 1 K, (if j ≤ 2^k then 1 / (2:ℝ)^k else 0)
       + (if j ≤ 2^K then 1 / (2:ℝ)^K else 0) ≤ 2 / (j:ℝ) by
    exact (le_add_of_nonneg_right (by split <;> positivity)).trans h
  induction K with
  | zero =>
    by_cases hj1 : j ≤ 1
    · have : j = 1 := by omega
      simp [this]
    · simp [hj1]; positivity
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases h₀ : j ≤ 2^k
    · have h₁ : j ≤ 2^(k+1) :=
        h₀.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (by omega))
      rw [ite_eq_left h₀] at ih
      rw [ite_eq_left h₁, pow_succ]
      convert ih using 1
      ring
    · have hz : ∑ i ∈ Icc 1 k, (if j ≤ 2^i then 1 / (2:ℝ)^i else 0) = 0 := by
        refine sum_eq_zero fun i hi => ite_eq_right ?_
        exact fun h₁ => h₀ (h₁.trans (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hi).2))
      rw [hz, zero_add]
      split
      · rename_i hl
        have hl' : (j:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hl
        rw [← add_div, show (1:ℝ)+1=2 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) hj' hl'
      · simp; positivity

def badCount (H : ℕ → ℕ → ℝ) (L : ℝ) (k : ℕ) : ℕ :=
  ((Icc 1 (2^k)).filter (fun j => ¬ Good H j L)).card

theorem dyadic_sum_bound (h : Controls E H) (hc : 0 < C) (hs : Moment E C)
    (hL : 0 < L) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (badCount H L k : ℝ) / 2^k ≤ 6 * C * K / L^2 := by
  let s := (Icc 1 (2^K)).filter (fun j => ¬ Good H j L)
  have hfrac (k : ℕ) (hk : k ∈ Icc 1 K) :
      (badCount H L k : ℝ) / 2^k =
      ∑ j ∈ s, if j ≤ 2^k then 1 / (2:ℝ)^k else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    have sub : 2^k ≤ (2:ℕ)^K := pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hk).2
    have heq : s.filter (fun j => j ≤ 2^k) =
        (Icc 1 (2^k)).filter (fun j => ¬ Good H j L) := by
      ext j
      simp only [s, mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨⟨hj,_⟩,hb⟩,hj'⟩ => ⟨⟨hj,hj'⟩,hb⟩,
        fun ⟨⟨hj,hj'⟩,hb⟩ => ⟨⟨⟨hj,hj'.trans sub⟩,hb⟩,hj'⟩⟩
    rw [heq]
    rfl
  have hhs := harmonic_exception_bound h hs hL (show 1 ≤ (2:ℕ)^K by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hlog : Real.log (2 + ((2^K:ℕ):ℝ)) ≤ 3 * K := by
    refine le_trans (log_le_loss (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))) ?_
    have hkr : (1:ℝ) ≤ K := by exact_mod_cast hK
    unfold loss
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ = _ := sum_congr rfl hfrac
    _ = ∑ j ∈ s, ∑ k ∈ Icc 1 K, if j ≤ 2^k then 1 / (2:ℝ)^k else 0 := sum_comm
    _ ≤ ∑ j ∈ s, (2:ℝ) / j :=
      sum_le_sum fun j hj => dyadic_weight (mem_Icc.mp (mem_filter.mp hj).1).1 K
    _ = 2 * ∑ j ∈ s, (1:ℝ) / j := by simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ ≤ 2 * (C * Real.log (2 + ((2^K:ℕ):ℝ)) / L^2) :=
      mul_le_mul_of_nonneg_left hhs (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith

/-- Nine out of ten dyadic cutoffs have at least nine out of ten
good sizes, for the very same constant and all batch sizes at once. -/
theorem dyadic_density (h : Controls E H) (hc : 0 < C) (hs : Moment E C)
    (hL : 0 < L) (hLC : 600 * C ≤ L^2) {K : ℕ} (hK : 1 ≤ K) :
    9 * K ≤ 10 * ((Icc 1 K).filter fun k =>
      9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good H j L).card).card := by
  let p (k : ℕ) := 9 * 2^k ≤ 10 * ((Icc 1 (2^k)).filter fun j => Good H j L).card
  let t := (Icc 1 K).filter (fun k => ¬ p k)
  have h' := dyadic_sum_bound h hc hs hL hK
  have hr : (t.card:ℝ) * (1/10) ≤ (K:ℝ)/100 := by
    calc
      _ = ∑ _k ∈ t, (1:ℝ)/10 := by simp
      _ ≤ ∑ k ∈ t, (badCount H L k : ℝ) / 2^k := by
        apply sum_le_sum
        intro k hk
        have hb := (mem_filter.mp hk).2
        unfold p at hb
        have hcard := card_filter_add_card_filter_not (s := Icc 1 (2^k))
          (fun j => Good H j L)
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
        have hn : 2^k ≤ 10 * badCount H L k := by
          unfold badCount
          omega
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        simp only [one_mul, mul_comm (badCount H L k : ℝ)]
        exact_mod_cast hn
      _ ≤ ∑ k ∈ Icc 1 K, (badCount H L k : ℝ) / 2^k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 6 * C * K / L^2 := h'
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hLC (Nat.cast_nonneg (α := ℝ) K)]
  have hb : 10 * t.card ≤ K := by
    have hh : 10 * (t.card:ℝ) ≤ K := by linarith
    exact_mod_cast hh
  have hc' := card_filter_add_card_filter_not (s := Icc 1 K) p
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc'
  change 9 * K ≤ 10 * ((Icc 1 K).filter p).card
  change ((Icc 1 K).filter p).card + t.card = K at hc'
  omega

/-- Lower estimate for harmonic mass, without a limiting argument. -/
theorem harmonic_lower (M : ℕ) :
    Real.log ((M:ℝ)+1) ≤ ∑ j ∈ Icc 1 M, 1 / (j:ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), Nat.cast_succ]
    have hp : (0:ℝ) < M + 1 := by positivity
    have hl := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < ((M:ℝ)+1+1) / (M+1) by positivity)
    rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at hl
    linarith

/-- In particular the good sizes have positive lower logarithmic density.
Increasing L makes the density lower bound arbitrarily close to one. -/
theorem log_density (h : Controls E H) (hc : 0 < C) (hs : Moment E C)
    (hL : 0 < L) (hM : 1 ≤ M) :
    (1 - 2*C / L^2) * Real.log ((M:ℝ)+1) ≤
      ∑ j ∈ (Icc 1 M).filter (fun j => Good H j L), 1 / (j:ℝ) := by
  have hlog : Real.log (2 + (M:ℝ)) ≤ 2 * Real.log ((M:ℝ)+1) := by
    rw [show (2:ℝ) * Real.log ((M:ℝ) + 1) = Real.log (((M:ℝ) + 1)^2) by rw [Real.log_pow]; norm_num]
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hbad := harmonic_exception_bound h hs hL hM
  have hu : C * Real.log (2 + (M:ℝ)) / L^2 ≤
      (2*C / L^2) * Real.log ((M:ℝ)+1) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have hl := harmonic_lower M
  rw [← sum_filter_add_sum_filter_not (Icc 1 M) (fun j => Good H j L)] at hl
  linarith

open Filter Topology

theorem log_nat_atTop :
    Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem natural_density (h : Controls E H) (hc : 0 < C) (hs : Moment E C) :
    Tendsto (fun M : ℕ =>
      ((((Icc 1 M).filter (fun j => ¬ Good H j (loss j))).card:ℝ) / M))
      atTop (𝓝 0) := by
  have hl : Tendsto loss atTop atTop :=
    tendsto_atTop_mono (fun j => by change Real.log j ≤ 2 + Real.log j; linarith)
      log_nat_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop hl)
  · exact Eventually.of_forall (fun M => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [div_le_iff₀ (show (0:ℝ) < M by exact_mod_cast hM), div_mul_eq_mul_div]
    exact natural_exception_bound h hc hs hM

/-- Elementary version of logarithms being smaller than every positive power. -/
theorem loss_eventually_le_rpow (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, max B (loss j) ≤ (j:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1, log_nat_atTop.eventually (eventually_ge_atTop 2),
    log_nat_atTop.eventually (eventually_ge_atTop B),
    log_nat_atTop.eventually (eventually_ge_atTop (8 / ε^2))] with j hj h₂ hB h₈
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hlog : 0 ≤ Real.log j := le_trans (by norm_num) h₂
  rw [Real.rpow_def_of_pos hp, show Real.log j * ε = Real.log j * ε/2 + Real.log j * ε/2 by ring,
    Real.exp_add, ← sq]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2)
  have h₈' := (div_le_iff₀ (by positivity)).mp h₈
  have hb := mul_le_mul_of_nonneg_right h₈' hlog
  unfold loss
  apply max_le <;> nlinarith [mul_nonneg hlog hε.le]

/-- The simultaneous lower bound has exponent 1/2 on one fixed density-one
set. The exceptional set and eventually quantifiers do not depend on r. -/
theorem exponent_sandwich (B : ℝ)
    (hub : ∀ᶠ j : ℕ in atTop, H j 1 ≤ B * Real.sqrt j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, Good H j (loss j) →
      (∀ r : ℕ, 1 ≤ r → (j:ℝ)^((1:ℝ)/2 - ε) ≤ Real.sqrt (1 + Real.log r) * H j r) ∧
      (j:ℝ)^((1:ℝ)/2 - ε) ≤ H j 1 ∧ H j 1 ≤ (j:ℝ)^((1:ℝ)/2 + ε) := by
  filter_upwards [loss_eventually_le_rpow B hε, hub, eventually_ge_atTop 1] with j hB hu hj
  intro hg
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  obtain ⟨hB,hl⟩ := max_le_iff.mp hB
  have hlo (r : ℕ) (hr : 1 ≤ r) :
      (j:ℝ)^((1:ℝ)/2 - ε) ≤ Real.sqrt (1 + Real.log r) * H j r := by
    have hl' : 0 < loss j := by linarith [loss_ge_two hj]
    rw [Real.rpow_sub hj', ← Real.sqrt_eq_rpow]
    refine le_trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hl' hl) ?_
    rw [div_le_iff₀ hl']
    convert hg r hr using 1
    ring
  refine ⟨hlo, by simpa using hlo 1 le_rfl, ?_⟩
  rw [Real.rpow_add hj', ← Real.sqrt_eq_rpow, mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))

end
end BorderRank.Density
