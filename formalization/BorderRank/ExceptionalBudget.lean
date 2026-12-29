import BorderRank.ExceptionalTrial

/-! # Rounding the initial number of scalar slots -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering Filter
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms} {k P N : ℕ}
    {x : Triple → Prop} {a : Size} {q : Triple} {v c U B C L A R : ℝ}

def credit (k : ℕ) := exp (poly k^2/4)
def upfront (k P : ℕ) := credit k * radius k * poly k ^ P

theorem credit_ge (k : ℕ) : 1 ≤ credit k := one_le_exp_iff.mpr (by positivity)
theorem upfront_pos (k P : ℕ) : 0 < upfront k P := by
  have p := radius_pos k
  have e := poly_pos k
  have g := credit_ge k
  unfold upfront
  positivity

theorem poly_large : Tendsto poly atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro k
  exact le_add_of_nonneg_right zero_le_one

theorem radius_large : ∀ᶠ k : ℕ in atTop, 1 ≤ radius k := by
  have u := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [u.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with k hk
  change ((↑(k+1):ℝ)^4 / (2:ℝ)^(k+1)) < 1/2 at hk
  rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) k,div_lt_iff₀ (by positivity)] at hk
  rw [radius,one_le_div (pow_pos (poly_pos k) 2),Real.le_sqrt (by positivity) (M_pos k).le]
  unfold poly M
  linarith

theorem credit_range (P : ℕ) : ∀ᶠ k : ℕ in atTop,
    1 ≤ upfront k P * exp (-(poly k^2/8)) ∧
    8*(upfront k P * exp (poly k^2/8)) ≤ exp (poly k^2) := by
  filter_upwards [poly_large.eventually (eventually_ge_atTop (2*(P:ℝ)+20) ),
    radius_large] with k hk hr
  have hg := poly_ge k
  have hp := poly_pos k
  have hu : radius k ≤ exp (poly k) := by
    have h₁ : √(M k) ≤ M k := sqrt_le_iff.mpr
      ⟨(M_pos k).le,le_self_pow₀ (M_ge k) (by decide)⟩
    apply (div_le_self (sqrt_nonneg _) (one_le_pow₀ (n:=2) hg)).trans
    apply h₁.trans
    rw [← log_le_iff_le_exp (M_pos k),M,log_pow]
    unfold poly
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) k)]
  have h₂ : poly k ≤ exp (poly k) := by linarith [add_one_le_exp (poly k)]
  unfold upfront credit
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le hr)
        (pow_pos hp P).le) (exp_pos (-(poly k^2/8))).le)
    rw [mul_right_comm,← exp_add]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (by linarith [sq_nonneg (poly k)])) (one_le_pow₀ hg)
  have h₃ : (8:ℝ) ≤ exp 8 := by linarith [add_one_le_exp 8]
  calc
    _ ≤ exp 8 * (exp (poly k^2/4) * exp (poly k) * exp (poly k)^P * exp (poly k^2/8)) := by
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hk hp.le,sq_nonneg (poly k),hg]

theorem slot_round {N : ℕ} {D : ℝ} (hn : 0 < N) (hl : (N:ℝ) ≤ D) :
    ∃ d : ℕ, 0 < d ∧ D ≤ (d:ℝ)*N ∧ (d:ℝ)*N ≤ 2*D := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have p := hp.trans_le hl
  have h₁ : D ≤ (⌈D/(N:ℝ)⌉₊:ℝ)*N := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (show 0 ≤ D/(N:ℝ) by positivity)) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h₂
  exact ⟨_,Nat.ceil_pos.mpr (by positivity),h₁,by linarith⟩

/-- This statement of the hitting problem is independent of the field.
The number N includes the extra length unit in the convolution. -/
def Hit (h : Arms) (k P : ℕ) (c U B : ℝ) (x : Triple → Prop)
    (q : Triple) (v : ℝ) : Prop :=
  Pos q ∧ ∃ N : ℕ, ∃ a : Size, 0 < N ∧ Positive a ∧ a 0+a 1+a 2 ≤ N ∧ (N:ℝ) ≤ exp (rate h q) ∧
    Trial h k P N c U B x q a ⟨0,0⟩ (v/(radius k*poly k^P))

theorem large_fee (hc : 0 < C) (B R : ℝ) (P : ℕ) : ∀ᶠ k : ℕ in atTop,
    4 * poly k * exp (5000*R^8) * fee C B (poly k^P) ≤ poly k^(P+2) := by
  filter_upwards [poly_large.eventually
    (eventually_ge_atTop (4*exp (5000*R^8)*C*exp (24000*B^2)*√32))] with k hk
  have hp := poly_pos k
  have hu := one_le_pow₀ (n:=P) (poly_ge k)
  have hh : √(poly k^P) ≤ poly k^P := Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans hu,le_self_pow₀ hu (by decide)⟩
  rw [fee,sqrt_mul (by norm_num),pow_add]
  linarith only [mul_le_mul_of_nonneg_right hk
      (show 0 ≤ poly k^P * poly k by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ poly k * exp (5000*R^8)*C*exp (24000*B^2)*√32
      by positivity)]

theorem realize {s : Contact K h} (li : ∀ i, s.Li i) (hl : 1 ≤ L) (hc : Upper.{u} c C U)
    (cheap : ∀ w, x w → Pos w ∧ (br (product K w):ℝ) ≤ (L*exp (5000*R^8))*exp (rate h w))
    (hp : 2 ≤ poly k) (hr : 1 ≤ radius k)
    (hf : 4 * poly k * exp (5000*R^8) * fee C B (poly k^P) ≤ poly k^(P+2))
    (he : 1 ≤ upfront k P * exp (-(poly k^2/8)) ∧
      8*(upfront k P * exp (poly k^2/8)) ≤ exp (poly k^2))
    (hit : Hit h k P c U B x q v) :
    Can s 0 (poly k^2) (credit k * v) (L * credit k * radius k * poly k ^ (2*P+3)) q := by
  obtain ⟨pq,N,a,hn,pa,ha,hN,trial⟩ := hit
  have hv (i) : 0 ≤ legs q i := by
    have h₀ := pq 0
    have h₁ := pq 1
    have h₂ := pq 2
    unfold legs;split_ifs <;> positivity
  refine ⟨fun i => add_nonneg (hv i) (sq_nonneg _),?_⟩
  let D := L*upfront k P*poly k^(P+2)*exp (rate h q)
  have hA : 1 ≤ upfront k P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (credit_ge k) hr) (one_le_pow₀ (poly_ge k))
  have hD : (N:ℝ) ≤ D := hN.trans
    (le_mul_of_one_le_left (exp_pos _).le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hl hA) (one_le_pow₀ (poly_ge _))))
  obtain ⟨d,hd,hlo,hhi⟩ := slot_round hn hD
  have hL := zero_lt_one.trans_le hl
  have hP := poly_pos k
  have hR := radius_pos k
  have g := upfront_pos k P
  have pay := trial.pay li hc cheap (by positivity) hd g he.1 he.2
      ((show _ ≤ D by
        unfold D
        linarith only [mul_le_mul_of_nonneg_right hf
          (show 0 ≤ L*upfront k P*exp (rate h q) by positivity)]).trans hlo)
  rw [upfront,show credit k*radius k*poly k ^ P * (v/(radius k*poly k^P)) = credit k*v
      by field_simp] at pay
  refine ⟨expand d a,?_,pay⟩
  have h' : (expand d a 0:ℝ)+expand d a 1+expand d a 2 ≤ (d:ℝ)*N := by
    have u : expand d a 0 + expand d a 1 + expand d a 2 ≤ d*N := by
      rw [expand_length pa]
      have u := Nat.mul_le_mul_left d ha
      have p := pa 0
      have e : d * (a 0+a 1+a 2-1)+d=d*(a 0+a 1+a 2) := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
      omega
    exact_mod_cast u
  apply h'.trans (hhi.trans _)
  unfold D upfront
  rw [show 2*P+3=P+(P+2)+1 by omega,pow_succ (poly k) (P+(P+2)),pow_add (poly k) P (P+2)]
  linarith only [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ L*credit k*radius k*poly k^P*poly k^(P+2)*exp (rate h q) by
      have := credit_ge k;positivity)]

end BorderRank.Exceptional.Stop
