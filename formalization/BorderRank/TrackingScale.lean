import BorderRank.TrackingSites

/-! A regular tree of integer windows. Its depth depends only on the
curve exponent. Each subdivision leaves enough time for a correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Steering
variable {α : ℝ} {M d : ℕ}

def relative (d : ℕ) : ℝ := 128*2^d

structure Levels (α : ℝ) (M d : ℕ) where
  block : Block α M
  k : ℕ
  b : ℕ
  dim : spread α M ≤ k
  dim' : (k:ℝ) ≤ 2*spread α M
  branch : 16 ≤ b
  mesh : 10^40*b^2 ≤ k
  comparable : √M ≤ relative d * (b^d*k:ℕ)
  small : 64*((b^d*k:ℕ):ℝ) ≤ √M

theorem depth_exists (hb : α < 1) : ∃ d : ℕ, 1 ≤ d ∧ 2 ≤ (1-α)*d := by
  obtain ⟨d,h⟩ := exists_nat_ge (2/(1-α))
  exact ⟨d+1,by omega,by push_cast;linarith [(div_le_iff₀ (by linarith : 0 < 1-α)).mp h]⟩

theorem levels (ha : 1/2 < α) (hb : α < 1) (hd : 1 ≤ d) (h : 2 ≤ (1-α)*d) :
    ∀ᶠ M : ℕ in atTop, Nonempty (Levels α M d) := by
  have sp : Tendsto (fun M : ℕ => spread α M) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have cp : Tendsto (fun M : ℕ => scale α M) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [blocks ha hb,sp.eventually (eventually_ge_atTop (10^80)),
    cp.eventually (eventually_ge_atTop (128*16^d))] with M s large tall
  let k := ⌈spread α M⌉₊
  let R := (scale α M/128) ^ ((d:ℝ)⁻¹)
  let b := ⌊R⌋₊
  have pd : d ≠ 0 := by omega
  have pr : 0 ≤ R := by unfold R scale; positivity
  have er : R^d = scale α M/128 := rpow_inv_natCast_pow (by unfold scale; positivity) pd
  have hk := Nat.le_ceil (spread α M)
  have hk' : (k:ℝ) ≤ 2*spread α M := by
    unfold k
    linarith [Nat.ceil_lt_add_one s.spread_pos.le,s.wide]
  have pb : 16 ≤ b := by
    apply Nat.le_floor
    apply le_of_pow_le_pow_left₀ pd pr
    rw [er];push_cast;linarith
  have pm : 1 ≤ (M:ℝ) := by exact_mod_cast s.large
  have pk := s.spread_pos
  have lo : (b:ℝ)^d ≤ scale α M/128 :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le pr) d).trans_eq er
  have hi : scale α M/128 ≤ ((b:ℝ)+1)^d :=
    er.symm.le.trans (pow_le_pow_left₀ pr (Nat.lt_floor_add_one R).le _)
  have m : (b:ℝ)^4 ≤ spread α M := by
    have p : 0 < (M:ℝ) := by linarith
    have sl : scale α M ≤ √M := by
      rw [scale,sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le pm (by linarith)
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ)^d)
      (show (b:ℝ)^d ≤ √M by linarith [sqrt_nonneg (M:ℝ)]) 4
    rw [show √(M:ℝ)^4 = (M:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt p.le]] at h₁
    have h₂ : (M:ℝ)^2 ≤ spread α M ^ d := by
      rw [spread,← rpow_mul_natCast p.le,← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le pm
      norm_num; exact h
    rw [← pow_mul,mul_comm,pow_mul] at h₁
    exact le_of_pow_le_pow_left₀ pd (by positivity) (h₁.trans h₂)
  have mesh : 10^40*b^2 ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul large m (by positivity) pk.le,
      pow_le_pow_left₀ pk.le hk 2]
  refine ⟨⟨s,k,b,hk,hk',pb,mesh,?_,?_⟩⟩
  · have bp : (16:ℝ) ≤ b := by exact_mod_cast pb
    have y := hi.trans (pow_le_pow_left₀ (by positivity) (show (b:ℝ)+1 ≤ 2*b by linarith) d)
    rw [mul_pow] at y
    unfold relative
    push_cast
    linarith only [s.scale_identity,mul_le_mul y hk pk.le (by positivity)]
  push_cast
  linarith only [s.scale_identity,
    mul_le_mul lo hk' (by positivity) (by unfold scale;positivity)]

end BorderRank.Tracking
