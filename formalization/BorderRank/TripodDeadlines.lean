import BorderRank.HeatGame
import BorderRank.StopGrid
import BorderRank.TripodPhase

/-! Retaining deadlines while reserving enough room to clear the last
mesh. All losses are absolute multiples of the capped ray bound. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def mass (I : Finset ℕ) (H : ℕ → ℝ) := ∑ i ∈ I, 1/H i^2

def cutoff (C : ℝ) (M : ℕ) := ⌈(C+20)*(1+log M)⌉₊

def charge (B₀ C : ℝ) := 1000*phaseK*B₀*C

structure Kept (B₀ C d : ℝ) (J M : ℕ) (H : ℕ → ℝ) (S : Finset ℕ) : Prop where
  base : 4 ≤ B₀
  bound : 1 ≤ C
  scale : 1 ≤ d
  large : 100*B₀*d^2 ≤ M
  sub : S ⊆ Ico J (J+M)
  cut : ∀ i ∈ S, cutoff C M ≤ i
  costs : ∀ i ∈ S, 1 ≤ H i
  floor : 1 ≤ mass S H
  retained : mass (Ico J (J+M)) H ≤ 4*mass S H
  localBound : ∀ i ∈ S, near S (d^2) (fun j => 1/H j^2) i ≤
    8*logarithm (d^2) M*(1/H i^2)

variable {B₀ C d B : ℝ} {J M : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}

theorem mass_cap (hs : S ⊆ Ico J (J+M)) (hh : ∀ i ∈ S, 1 ≤ H i) :
    mass S H ≤ M := by
  have hp (i : ℕ) (hi : i ∈ S) : 1/H i^2 ≤ 1 := by
    have he := one_le_pow₀ (hh i hi) (n:=2)
    exact div_le_self zero_le_one he
  apply (sum_le_sum hp).trans
  simpa using (show (S.card:ℝ) ≤ (Ico J (J+M)).card from by exact_mod_cast card_le_card hs)

theorem log_floor (hb : 4 ≤ B₀) (hd : 1 ≤ d) (hl : 100*B₀*d^2 ≤ M) :
    1 ≤ logarithm (d^2) M := by
  have hd' : 0 < d := by linarith
  have h₁ : 4 ≤ 1+(M:ℝ)/d^2 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_right hb (sq_nonneg d),sq_nonneg d]
  have h₂ := log_le_log (by norm_num) h₁
  rw [show (4:ℝ)=2^2 by norm_num, log_pow] at h₂
  unfold logarithm
  norm_num at h₂
  linarith only [h₂,half_lower]

theorem large_ray (hb : 4 ≤ B₀) (hd : 1 ≤ d) (hm : 1 ≤ M) (hb' : 1+100*B₀ ≤ B)
    (hl : B*ray 1 d M < M) : 100*B₀*d^2 ≤ M := by
  have hd' : 0 < d := by linarith
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hq : 0 < 1+(M:ℝ)/d^2 := by positivity
  have h₁ : (M:ℝ) / (1 + M/d^2) ≤ ray 1 d M := by
    have hx := log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [log_inv] at hx
    unfold ray
    rw [one_mul,div_one,show (M:ℝ) / (1 + M/d^2) =
      d^2*(1-(1+(M:ℝ)/d^2)⁻¹) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ B)).trans_lt hl
  rw [← mul_div_assoc,div_lt_iff₀ hq,mul_comm B] at h₂
  have h₃ := (mul_lt_mul_iff_right₀ hp).mp h₂
  rw [mul_comm (100*B₀),← le_div_iff₀' (by positivity)]
  linarith

theorem cutoff_price (hc : 1 ≤ C) (hm : 1 ≤ M) :
    (C+14)*log M ≤ rate * cutoff C M := by
  have h₁ : 1 ≤ rate := by unfold rate; linarith [half_lower]
  have h₂ : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
  have h₃ : (C+20)*(1+log M) ≤ (cutoff C M:ℝ) := Nat.le_ceil _
  linarith only [hc,h₂,h₃,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (cutoff C M))]

theorem charge_ge (hb : 4 ≤ B₀) (hc : 1 ≤ C) :
    1000*B₀*C ≤ charge B₀ C := by
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right phaseK_ge (show 0 ≤ B₀*C by
    exact mul_nonneg (by linarith) (by linarith))]

theorem keep (hb : 4 ≤ B₀) (hc : 1 ≤ C) (hd : 1 ≤ d) (hm : 1 ≤ M)
    (hh : ∀ i ∈ Ico J (J+M), 1 ≤ H i) (hc' : charge B₀ C ≤ B)
    (big : B*ray 1 d M < mass (Ico J (J+M)) H) :
    ∃ S, Kept B₀ C d J M H S := by
  let I := Ico J (J+M)
  have h₀ := (charge_ge hb hc).trans hc'
  have hb' : 1 + 100*B₀ ≤ B := by
    linarith only [hb,h₀,mul_le_mul_of_nonneg_left hc (show 0 ≤ B₀ by linarith)]
  have hl := large_ray hb hd hm hb' (big.trans_le (mass_cap (subset_refl _) hh))
  have h₁ := log_floor hb hd hl
  have h₂ : ray 1 d M = d^2*logarithm (d^2) M := by simp [ray,logarithm]
  have hr : 1 ≤ ray 1 d M := by rw [h₂]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) h₁
  have hr' : logarithm (d^2) M ≤ ray 1 d M := by
    rw [h₂]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hd)
  have hr'' : d^2 ≤ ray 1 d M := by rw [h₂]; exact le_mul_of_one_le_right (sq_nonneg _) h₁
  have hd' : 0 < d := by linarith
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have ht : log M ≤ 3 * ray 1 d M := by
    have ha := log_le_log (show 0 < (M:ℝ)/d^2 by positivity)
      (show (M:ℝ)/d^2 ≤ 1+ M/d^2 by linarith)
    rw [log_div hm'.ne' (by positivity),log_pow] at ha
    norm_num at ha
    unfold logarithm at hr'
    nlinarith [log_le_sub_one_of_pos hd']
  have hcut : (cutoff C M:ℝ) ≤ B/2 * ray 1 d M := by
    have h₃ : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
    have h₄ : (cutoff C M:ℝ) < (C+20)*(1+log M)+1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
    have h₅ : 4*(C+20)+1 ≤ B/2 := by
      linarith only [hc,h₀,mul_le_mul_of_nonneg_right hb (show 0 ≤ C by linarith)]
    linarith only [h₄,mul_le_mul_of_nonneg_left (add_le_add hr ht)
      (show 0 ≤ C+20 by linarith),hr,mul_le_mul_of_nonneg_right h₅ (show 0 ≤ ray 1 d M by linarith)]
  let ok := fun i => cutoff C M ≤ i
  let P := I.filter ok
  have hp : P ⊆ I := filter_subset _ _
  have hcst (i) (hi : i ∈ P) : 1 ≤ H i := hh i (hp hi)
  have lose : mass (I.filter (fun i => ¬ok i)) H ≤ (cutoff C M:ℝ) := by
    apply mass_cap (J := 0) _ (fun i hi => hh i (mem_filter.mp hi).1)
    intro i hi
    exact mem_Ico.mpr ⟨Nat.zero_le _,by have := (mem_filter.mp hi).2; unfold ok at this; omega⟩
  have hlo : mass I H ≤ 2*mass P H := by
    have eq : mass P H + mass (I.filter (fun i => ¬ok i)) H = mass I H :=
      sum_filter_add_sum_filter_not I ok (fun i => 1/H i^2)
    change B*ray 1 d M < mass I H at big
    linarith only [big,hcut,lose,eq]
  obtain ⟨S,hS,hs,hnear⟩ := select_half hp (one_le_pow₀ hd) hm
    (v := fun i => 1/H i^2) (fun _ _ => by positivity)
  change mass P H ≤ 2*mass S H at hs
  have hret : mass I H ≤ 4*mass S H := by linarith
  change B*ray 1 d M < mass I H at big
  have hfloor : 1 ≤ mass S H := by
    linarith only [hret,big,hb',hb,mul_le_mul_of_nonneg_left hr (show 0 ≤ B by linarith)]
  refine ⟨S,hb,hc,hd,hl,hS.trans hp,fun i hi => (mem_filter.mp (hS hi)).2,
    fun i hi => hcst i (hS hi),hfloor,hret,?_⟩
  intro i hi
  apply le_trans _ (hnear i hi)
  exact sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => by unfold weight; positivity)

end BorderRank.Tripod.Capped
