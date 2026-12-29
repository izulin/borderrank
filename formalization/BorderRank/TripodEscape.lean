import BorderRank.TripodRun
import BorderRank.TripodConversion

/-!
# From the finite shift runs to the compression bound in Theorem 2.1(i)

The schedule and all its constants are chosen here. The remaining geometric
input is expressed by System.ShiftRuns, an existence statement for the finite
trees of actual full and mixed prices on the permitted bit lengths.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod
open Real Finset

def firstLength (sigma D : ℝ) := ⌈2^28 * D^2 / sigma⌉₊

def lengthAt (sigma D : ℝ) (j : ℕ) : ℕ := (2^22)^j * firstLength sigma D

theorem footprint (sigma D : ℝ) (K : ℕ) :
    ∑ j ∈ range K, lengthAt sigma D j ≤ lengthAt sigma D K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    refine le_trans (Nat.add_le_add_right ih _) ?_
    unfold lengthAt
    rw [pow_succ _ k]
    nlinarith [Nat.zero_le ((2^22)^k * firstLength sigma D)]

theorem initial_length (h : Arms) {D : ℝ} (hd : 1 ≤ D) :
    2^28 * D^2 ≤ firstLength h.sigma D * h.sigma ∧
    (firstLength h.sigma D : ℝ)*h.sigma ≤ 2^29 * D^2 := by
  have hS := h.sigma_pos
  have hU : h.sigma ≤ 1 := by
    rw [h.sigma_eq]
    have j := mul_le_of_le_one_right h.Apos.le h.tlt.le
    have k := mul_le_of_le_one_right (mul_pos h.Apos h.tpos).le
      (show 1-h.t ≤ 1 by linarith [h.tpos])
    linarith [h.A_le]
  constructor
  · exact (div_le_iff₀ hS).mp (Nat.le_ceil _)
  · have q : ((firstLength h.sigma D:ℝ)-1) * h.sigma < 2^28 * D^2 := by
      apply (lt_div_iff₀ hS).mp
      unfold firstLength
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2^28 * D^2 / h.sigma by positivity)]
    nlinarith only [hd,hU,q]

theorem dyadic_padding {r : ℕ} (hr : 0 < r) :
    ∃ L : ℕ, (r:ℝ) ≤ 2^L ∧ (2:ℝ)^L ≤ 2*r := by
  obtain ⟨n,x,y⟩ := exists_nat_pow_near (show (1:ℝ) ≤ r by exact_mod_cast hr)
    (show (1:ℝ) < 2 by norm_num)
  exact ⟨n+1,y.le,by rw [pow_succ]; linarith⟩

private theorem choose_levels {d L : ℕ} (hd : 0 < d) :
    ∃ K : ℕ, (K = 0 ∨ (2^22)^K * d ≤ L) ∧ L < (2^22)^(K+1) * d := by
  by_cases H : d ≤ L
  · have h : 0 < (d:ℝ) := by exact_mod_cast hd
    obtain ⟨k,l,u⟩ := exists_nat_pow_near ((one_le_div h).mpr (show (d:ℝ) ≤ L by exact_mod_cast H))
      (show (1:ℝ) < 2^22 by norm_num)
    refine ⟨k,Or.inr ?_,?_⟩
    · exact_mod_cast (le_div_iff₀ h).mp l
    · exact_mod_cast (div_lt_iff₀ h).mp u
  · exact ⟨0,Or.inl rfl,by norm_num; omega⟩

private theorem radix_bits (k : ℕ) :
    logb 2 ((((2^22)^k : ℕ) : ℝ)) = 22 * k := by
  have h : logb 2 2 = 1 := by simpa only [bits_one] using logb_bits 1
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,logb_pow,logb_pow,h]
  push_cast
  ring

theorem schedule (h : Arms) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    {D : ℝ} (hd : 1 ≤ D) {r L : ℕ} (hr : 0 < r) (hl : (r:ℝ) ≤ 2^L) :
    ∃ K : ℕ, (∑ j ∈ range K, lengthAt h.sigma D j) ≤ L ∧
      logb 2 (1 + h.A*h.t*log r/D^2) ≤ 53 + 22 * K := by
  have s := h.sigma_pos
  have a := h.Apos
  have t := h.tpos
  have ln := log_natCast_nonneg r
  have dp : 0 < D := by linarith
  have d : 0 < firstLength h.sigma D := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k,fits,upper⟩ := choose_levels (L := L) d
  refine ⟨k, ?_, ?_⟩
  · rcases fits with e | e
    · simp [e]
    · exact (footprint _ _ _).trans e
  let B : ℝ := (((2^22)^k : ℕ):ℝ)
  have Bge : 1 ≤ B := by unfold B; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have log_bound : log r ≤ L := by
    have q := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at q
    linarith only [q,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show (0:ℝ) < 2 by norm_num)) (Nat.cast_nonneg (α:=ℝ) L)]
  have Ltop : (L:ℝ) ≤ B * 2^22 * firstLength h.sigma D := by
    unfold B
    rw [pow_succ] at upper
    exact_mod_cast upper.le
  have price : 1 + h.A*h.t*log r/D^2 ≤ (2:ℝ)^53 * B := by
    have h1 := mul_le_mul_of_nonneg_left (log_bound.trans Ltop) (mul_pos a t).le
    have h2 := mul_le_mul_of_nonneg_right (h.sigma_lower hu hv)
      (show 0 ≤ B * 2^22 * firstLength h.sigma D by positivity)
    have h3 := mul_le_mul_of_nonneg_left (initial_length h hd).2
      (show 0 ≤ B by linarith)
    have h4 := mul_le_mul_of_nonneg_right Bge (sq_nonneg D)
    apply (le_sub_iff_add_le').mp (show h.A*h.t*log r/D^2 ≤ 2^53*B-1 from ?_)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h1,h2,h3,h4,show 0 < D^2 by positivity]
  have z := (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
    (show 0 < 1 + h.A*h.t*log r/D^2 by positivity) (by positivity)).mpr price
  have lb : logb 2 2 = 1 := by
    calc
      logb 2 2 = logb 2 (bits 1) := by rw [bits_one]
      _ = 1 := logb_bits _
  rw [logb_mul (by positivity) (by positivity),logb_pow,lb,show logb 2 B = 22*k from radix_bits _] at z
  norm_num at z
  exact z

universe u

/-- Finite geometric input to the compression argument. Each slot holds its own
source tensor. V₀ denotes the image chosen by closedness before shifting. -/
def System.ShiftRuns {T : Type u} (S : System T) (h : Arms) : Prop :=
  ∀ {r : ℕ} {X V : T}, 0 < r → 0 < S.f X → 0 < S.f V → S.conv r X 1 V →
    ∀ L K : ℕ, (r:ℝ) ≤ 2^L → (2:ℝ)^L ≤ 2*r →
    (∑ j ∈ range K, lengthAt h.sigma (S.gap V) j) ≤ L →
    ∃ (V₀ : T) (m J : ℕ), S.f V / 2 ≤ S.f V₀ ∧ 10000 ≤ (m:ℝ) ∧
      (J:ℝ)^2 ≤ bits m ∧
      Run m J (L + logb 2 (S.f X) + 1) K 0 1 (logb 2 (S.f V₀))

def escapeFactor := bits (-(3 + 53*exponent))

theorem escapeFactor_pos : 0 < escapeFactor := bits_pos _

/-- Appendix A's passage from local price comparisons to Theorem 2.1(i). -/
theorem System.escape {T : Type u} (S : System T) (h : Arms)
    (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) (runs : S.ShiftRuns h) :
    S.Escape h.A h.t exponent escapeFactor := by
  intro r X V hr fx fv conv
  obtain ⟨L,lo,hi⟩ := dyadic_padding hr
  obtain ⟨K,fits,count⟩ := schedule h hu hv (S.gap_ge fv) hr lo
  obtain ⟨V₀,m,J,approx,hm,hJ,tree⟩ := runs hr fx fv conv L K lo hi fits
  have step := tree.bound hm hJ
  have base : logb 2 2 = 1 := by
    calc
      logb 2 2 = logb 2 (bits 1) := by rw [bits_one]
      _ = 1 := logb_bits _
  have pay := (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
    (show 0 < (2:ℝ)^L by positivity) (by positivity)).mpr hi
  rw [logb_pow,logb_mul (by norm_num) (by positivity),base] at pay
  have app := (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
    (show 0 < S.f V / 2 by positivity) (by linarith)).mpr approx
  rw [logb_div fv.ne' (by norm_num),base] at app
  have a := h.Apos
  have t := h.tpos
  have d : 0 < S.gap V := by linarith [S.gap_ge fv]
  have ln := log_natCast_nonneg r
  have ec : 0 < exponent := by rw [exponent_value]; norm_num
  have high := mul_le_mul_of_nonneg_left count ec.le
  have bitsP := escapeFactor_pos
  apply (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
    (by positivity) (by positivity)).mp
  unfold escapeFactor
  rw [logb_mul (bits_pos _).ne' (by positivity),logb_bits,logb_div (by positivity) fv.ne',
    logb_mul (by positivity) fx.ne']
  have logpower (x : ℝ) (hx : 0 < x) : logb 2 (x^exponent) = exponent * logb 2 x := by
    unfold logb
    rw [log_rpow hx]
    ring
  rw [logpower _ (by positivity)]
  push_cast at step
  unfold exponent at high ⊢
  unfold gain at high step ⊢
  linarith only [app,pay,step,high]

end BorderRank.Tripod
