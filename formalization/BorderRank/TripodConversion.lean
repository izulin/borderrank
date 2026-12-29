import BorderRank.TripodSystem

/-!
# Section 3. From compression to strict lower bounds

The two hypotheses on the conversion system are precisely parts (i) and
(ii) of Theorem 2.1. Constants are chosen before the system, the tensor
dimensions, the arm lengths, and the multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod
open Real
universe u

/-- Explicit loss used to transport the estimate from one output to b outputs. -/
def conversionFactor (c K C : ℝ) := K / (C * ((1 + C)^2)^c)

theorem factor_pos {c K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < conversionFactor c K C := by
  unfold conversionFactor
  positivity

private theorem scaled_rpow {x y U : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : 1 ≤ U) (h : x ≤ U * y) {c : ℝ} (hc : 0 < c) :
    (1+x)^c ≤ U^c * (1+y)^c := by
  rw [← Real.mul_rpow (by linarith : 0 ≤ U) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hc.le

namespace System

variable {T : Type u} (S : System T) {A t c K C : ℝ} {a b : ℕ} {X Y : T}

/-- Single-output lower bound of Theorem 2.1(i). -/
def Escape (A t c K : ℝ) : Prop :=
  ∀ {a : ℕ} {X V : T}, 0 < a → 0 < S.f X → 0 < S.f V → S.conv a X 1 V →
    K * (1 + A*t*log a/(S.gap V)^2)^c ≤ a*S.f X / S.f V

/-- The auxiliary constructions of Theorem 2.1(ii). -/
def Labels (A C : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ X V, 0 < S.f X ∧ 0 < S.f V ∧ S.conv b X 1 V ∧
    b*S.f X ≤ C*S.f V ∧ S.gap V ≤ C*(1+A*√(log b))

/-- The first assertion of Theorem 3.1 with the implicit constant displayed. -/
theorem conversion (hA : 0 < A) (ht : A ≤ t) (hc : 0 < c) (hK : 0 < K)
    (hC : 0 < C) (esc : S.Escape A t c K) (labels : S.Labels A C)
    (ha : 0 < a) (hb : 0 < b) (fx : 0 < S.f X) (fy : 0 < S.f Y)
    (h : S.conv a X b Y) :
    conversionFactor c K C * (1 + A^2*log a / (S.gap Y + A*√(log b))^2)^c ≤
      a * S.f X / (b*S.f Y) := by
  obtain ⟨U,V,fu,fv,hl,q,g⟩ := labels b hb
  have fw : 0 < S.f (S.prod X U) := by rw [S.f_mul]; positivity
  have fz : 0 < S.f (S.prod Y V) := by rw [S.f_mul]; positivity
  have E := esc ha fw fz (S.compress h hl)
  rw [S.f_mul, S.f_mul] at E
  have eta := S.price_ge hb fy h
  have F : a * (S.f X * S.f U) / (S.f Y * S.f V) ≤ a*S.f X/(b*S.f Y) * C := by
    calc
      _ = a*S.f X/(b*S.f Y) * ((b:ℝ)*S.f U/S.f V) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ fv).mpr q) (by positivity)
  have gY := S.gap_ge fy
  have gd : 0 < S.gap Y + A*√(log b) :=
    add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have gz : 0 < S.gap (S.prod Y V) := by linarith [S.gap_ge fz]
  have gz' : S.gap (S.prod Y V) ≤ (1+C) * (S.gap Y + A*√(log b)) := by
    rw [S.gap_mul fy fv]
    linarith [mul_le_mul_of_nonneg_left gY hC.le,
      show 0 ≤ A * √(log b) by positivity]
  have hlna := log_natCast_nonneg a
  have ht0 := lt_of_lt_of_le hA ht
  have L : A^2 * log a / (S.gap Y + A*√(log b))^2 ≤
      (1+C)^2 * (A*t*log a / (S.gap (S.prod Y V))^2) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have s := mul_le_mul (mul_le_mul_of_nonneg_right
      (show A^2 ≤ A*t by nlinarith) hlna)
      (pow_le_pow_left₀ gz.le gz' 2) (sq_nonneg _) (by positivity)
    linarith only [s]
  have lift := scaled_rpow (by positivity) (by positivity)
    (show 1 ≤ (1+C)^2 by nlinarith [sq_nonneg C]) L hc
  unfold conversionFactor
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left lift hK.le,
    mul_le_mul_of_nonneg_right (E.trans F) (show 0 ≤ ((1+C)^2)^c by positivity)]

private theorem iteration_price (hb : 0 < b) (hab : b < a)
    (fx : 0 < S.f X) (fy : 0 < S.f Y) (k : ℕ) (hk : 0 < k) :
    copies a b k * S.f (S.power X k) / (((b^2:ℕ):ℝ)*S.f (S.power Y k)) ≤
      3 * (a * S.f X / (b*S.f Y))^k := by
  rw [S.power_f _ _ hk, S.power_f _ _ hk, Nat.cast_pow]
  calc
    _ ≤ 3 * (b:ℝ)^2 * (a/(b:ℝ))^k * S.f X^k / ((b:ℝ)^2*S.f Y^k) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (copies_le hb hab k) (by positivity)) (by positivity)
    _ = _ := by
      rw [div_pow,div_pow,mul_pow,mul_pow]
      field_simp

private theorem iteration_scale (hA : 0 < A) (hb : 0 < b) (hab : b < a)
    (k : ℕ) :
    k * (log ((a:ℝ)/b) / (1/A^2 + log b)) ≤
      4 * (A^2*log (copies a b k)/(1+A*√(log ((b^2:ℕ):ℝ)))^2) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha := hb.trans hab
  have la : 0 ≤ log ((a:ℝ)/b) := log_nonneg ((one_le_div hb').mpr
    (by exact_mod_cast hab.le))
  have lb := log_natCast_nonneg b
  have budget : (k:ℝ)*log ((a:ℝ)/b) ≤ log (copies a b k) := by
    have m := Real.log_le_log (by positivity) (copies_bounds hb hab k).1
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at m
    norm_num at m
    linarith
  have denom : (1+A*√(log ((b^2:ℕ):ℝ)))^2 ≤ 4 * (1 + A^2 * log b) := by
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
    have e := Real.sq_sqrt (show 0 ≤ 2 * log (b:ℝ) by positivity)
    nlinarith only [sq_nonneg (1 - A*√(2*log (b:ℝ))), congrArg (fun z => A^2*z) e]
  have fm : 0 < 1+A*√(log ((b^2:ℕ):ℝ)) := by positivity
  calc
    _ = A^2 * (k * log ((a:ℝ)/b)) / (1+A^2*log b) := by field_simp
    _ ≤ A^2 * log (copies a b k) / (1 + A^2*log b) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left budget (sq_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have ln := Real.log_natCast_nonneg (copies a b k)
      linarith only [mul_le_mul_of_nonneg_left denom (show 0 ≤ A^2 * log (copies a b k) by positivity)]

theorem iterate_conversion (hA : 0 < A) (ht : A ≤ t) (hc : 0 < c) (hK : 0 < K)
    (hC : 0 < C) (esc : S.Escape A t c K) (labels : S.Labels A C)
    (hb : 0 < b) (hab : b < a) (fx : 0 < S.f X) (fy : 0 < S.f Y)
    (h : S.conv a X b Y) (hg : S.gap Y = 1)
    (k : ℕ) (hk : 0 < k) :
    conversionFactor c K C / (3 * (4:ℝ)^c) *
      (1 + k * (log ((a:ℝ)/b)/(1/A^2 + log b)))^c ≤
      (a * S.f X / (b*S.f Y))^k := by
  have e := S.conversion hA ht hc hK hC esc labels
    (copies_pos hb hab k) (pow_pos hb 2) (S.power_pos fx k hk) (S.power_pos fy k hk)
    (S.reuse hb h k hk)
  rw [S.power_gap fy hg k hk] at e
  have m := e.trans (S.iteration_price hb hab fx fy k hk)
  have l := log_natCast_nonneg b
  have l' := log_natCast_nonneg (copies a b k)
  have d : 0 ≤ log ((a:ℝ)/b) := log_nonneg ((one_le_div
    (show 0 < (b:ℝ) by exact_mod_cast hb)).mpr (by exact_mod_cast hab.le))
  have lift := scaled_rpow (by positivity) (by positivity)
    (show 1 ≤ (4:ℝ) by norm_num) (iteration_scale hA hb hab k) hc
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left lift (factor_pos (c:=c) hK hC).le,
    mul_le_mul_of_nonneg_right m (show 0 ≤ (4:ℝ)^c by positivity)]

end System

/-- The strict form of Theorem 3.1. The same lam works over every field
and placement for fixed constants in the two compression bounds. -/
theorem strict_conversion {c K C : ℝ} (hc : 0 < c) (hK : 0 < K) (hC : 0 < C) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ {T : Type u} (S : System T) {A t : ℝ},
      0 < A → A ≤ t → S.Escape A t c K → S.Labels A C →
      ∀ {a b : ℕ} {X Y : T}, 0 < b → b ≤ a → 0 < S.f X → 0 < S.f Y →
        S.conv a X b Y → S.gap Y = 1 →
        (1+lam*(log ((a:ℝ)/b)/(1/A^2+log b)))^c ≤ a*S.f X/(b*S.f Y) := by
  obtain ⟨lam,hl,h⟩ := amplify hc (show 0 < conversionFactor c K C / (3 * (4:ℝ)^c) from
    div_pos (factor_pos hK hC) (by positivity))
  refine ⟨lam,hl,?_⟩
  intro T S A t hA ht esc labels a b X Y hb hab fx fy conv hg
  have base := S.price_ge hb fy conv
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rcases hab.eq_or_lt with eq | lt
  · subst a
    simpa [div_self hb'.ne'] using base
  have l := log_natCast_nonneg b
  have z := Real.log_nonneg ((one_le_div hb').mpr (show (b:ℝ) ≤ a by exact_mod_cast hab))
  exact h _ _ (by positivity) base (S.iterate_conversion hA ht hc hK hC esc labels hb lt fx fy conv hg)

end BorderRank.Tripod
