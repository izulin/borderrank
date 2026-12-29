import BorderRank.Lower
import BorderRank.DensityBatch
import BorderRank.SteeringUniform

/-! The two uses of the capped estimate of Appendix C on actual geometric ranks. -/
noncomputable section
namespace BorderRank
open Density Filter Tripod Finset Real
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] {B C : ℝ}

def DyadicUpper (K : Type u) [Field K] (B : ℝ) :=
  ∀ i : ℕ, 1 ≤ i → overhead K i 1 ≤ B*√(i:ℝ)

namespace Contact
variable (s : Contact K symmetric)

def penalty (Y : Tensor K) (b : ℕ) := s.gap Y + symmetric.A*√(log b)
def ratio (X Y : Tensor K) (a b : ℕ) := (a:ℝ)*s.f X / (b*s.f Y)

def Capped (C : ℝ) : Prop :=
  ∀ {X Y : Tensor K} {a b : ℕ}, 1 ≤ a → 1 ≤ b → 0 < s.f X → 0 < s.f Y →
    Conv a X b Y → ∀ q : ℕ → ℕ, (∀ j : ℕ, 1 ≤ j → 1 ≤ q j ∧ q j ≤ a) →
    ∀ J M : ℕ, 1 ≤ J →
      ∑ j ∈ Ico J (J+M), 1 / overhead K j (q j) ^ 2 ≤
        C * s.ratio X Y a b ^ 2 * ray 1 (s.penalty Y b) M

def uncapped (B C : ℝ) :=
  (1+1+rate⁻¹+(B*√(1+4*1+2/rate)+1)^2)*(1+6*C)

/-- Theorem 3.2 from the capped inequality, with a maximum over all
integer batch sizes attained separately at each side. -/
theorem trade (hc : 0 ≤ C) (hB : 0 ≤ B) (hu : DyadicUpper K B) (ht : s.Capped C)
    {X Y : Tensor K} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 0 < s.f X) (hy : 0 < s.f Y) (h : Conv a X b Y) :
    ∃ E : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → IsGreatest
        {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal 1 a (overhead K) j r} (E j)) ∧
      ∀ J M : ℕ, 1 ≤ J →
        ∑ j ∈ Ico J (J+M), E j ≤
          uncapped B C * s.ratio X Y a b ^ 2 * ray 1 (s.penalty Y b) M := by
  have hn : (Icc 1 a).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,ha⟩⟩
  choose q hq hmin using fun j => exists_min_image _ (overhead K j) hn
  have he : 1 ≤ s.ratio X Y a b :=
    (one_le_div (by positivity : 0 < (b:ℝ)*s.f Y)).mpr (s.price h)
  have hd : 1 ≤ s.penalty Y b := (s.gap_ge hy).trans
    (le_add_of_nonneg_right (mul_nonneg symmetric.Apos.le (sqrt_nonneg _)))
  have all (j r : ℕ) (_ : 1 ≤ j) (hr : 1 ≤ r) := s.overhead_ge j r hr
  have hb' (i : ℕ) (hi : 1 ≤ i) : overhead K i 1 ≤ B * √(1+1*i) := by
    apply (hu i hi).trans
    gcongr
    linarith
  exact uncap_all ha rate_pos zero_lt_one hd hc he
    (fun j _ => zero_lt_one.trans_le (s.overhead_ge j (q j) (mem_Icc.mp (hq j)).1)) all
    (ht ha hb hx hy h q fun j _ => mem_Icc.mp (hq j))
    (shift_from_cost ha rate_pos zero_lt_one hB
      (fun j _ => hmin j a (mem_Icc.mpr ⟨ha,le_rfl⟩)) all hb' (normalized_substitution K ha))

theorem capped_identity (ht : s.Capped C) (J M : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Ico J (J+M), 1 / overhead K j 1 ^ 2 ≤ C * log (1+M) := by
  let Y := square K 1
  have f : s.f Y = 1 := by rw [show Y = square K 1 from rfl,s.square_price (by decide)];simp
  have d : s.gap Y = 1 := s.mm_gap (by decide) (by decide) (by decide)
  have p : 0 < s.f Y := f.symm ▸ zero_lt_one
  have e := ht (a := 1) (b := 1) le_rfl le_rfl p p (Deg.refl _) (fun _ => 1)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) J M hJ
  simpa [penalty,ratio,d,f,ray] using e

theorem prefix_moment (hc : 0 ≤ C) (ht : s.Capped C) :
    Moment (fun j => 1 / overhead K j 1 ^ 2) C := by
  intro m _
  have e := s.capped_identity ht 1 m le_rfl
  rw [Nat.add_comm, Ico_add_one_right_eq_Icc] at e
  exact e.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) hc)

/-- The length-m prefix only needs the conversion at size 2^m. -/
theorem single_moment (hc : 0 ≤ C) (ht : s.Capped C) {b : ℕ → ℝ}
    (h : BestBatch rate (overhead K) b) :
    MeanMoment (fun j => overhead K j 1) b C := by
  intro m hm
  let a := cost K m 1
  let Y := square K (2^m)
  have he : exp (rate*m) ≤ (a:ℝ) := by
    have t := s.total (r := 1) (n := 2^m) (by positivity)
    rwa [price_dyadic, Nat.cast_one,one_mul] at t
  have ha : 1 ≤ a := by
    have p : (0:ℝ) < a := (exp_pos _).trans_le he
    exact Nat.cast_pos.mp p
  have f : s.f Y = exp (rate*m) :=
    (s.square_price (by positivity)).trans (price_dyadic m)
  have d : s.gap Y = 1 := s.mm_gap (by positivity) (by positivity) (by positivity)
  have hy : 0 < s.f Y := f.symm ▸ exp_pos _
  have hx : 0 < s.f (unitTensor K 1) := by rw [s.diag]; norm_num
  choose! r hr using fun j hj => (h j hj).1
  let q (j : ℕ) := if j ≤ m then r j else 1
  have good (j : ℕ) (hj : 1 ≤ j) : 1 ≤ q j ∧ q j ≤ a := by
    unfold q
    split
    next lt =>
      have u := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lt) rate_pos.le)).trans he
      exact ⟨(hr j hj).1, Nat.cast_le.mp ((hr j hj).2.1.trans u)⟩
    exact ⟨le_rfl,ha⟩
  have t := ht ha (le_refl 1) hx hy (conv_br Y 1) q good 1 m le_rfl
  have p : s.penalty Y 1 = 1 := by simp [penalty,d]
  have v : s.ratio (unitTensor K 1) Y a 1 = overhead K m 1 := by
    simp [ratio,s.diag,overhead,a,f]
  rw [Nat.add_comm, Ico_add_one_right_eq_Icc, p, v] at t
  simp only [ray,one_pow,div_one,one_mul] at t
  refine le_trans (le_of_eq ?_) (t.trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)))
  apply sum_congr rfl
  intro j hj
  obtain ⟨a',b'⟩ := mem_Icc.mp hj
  rw [(hr j a').2.2,show q j = r j by simp [q,b']]

end Contact
namespace Geometry
variable [Infinite K] (G : Geometry K)
include G

/-- All three conclusions of Theorem 1.2, using one capped estimate. -/
theorem batch_mean (hc : 0 ≤ C) (hB : 0 < B) (hu : DyadicUpper K B)
    (ht : (G.point symmetric).Capped C) {b : ℕ → ℝ}
    (h : BestBatch rate (overhead K) b) :
    (∀ x : ℝ, x < √2 → ∀ᶠ m : ℕ in atTop, x ≤ mean b m) ∧
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m →
      (br (square K (2^m)):ℝ) ≤ exp (rate*m)*(m:ℝ)^((1:ℝ)/2-δ) →
      exp (-(δ^2+3*C/2+1))*(m:ℝ)^(δ^2) ≤ mean b m) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, mean b m ≤ (m:ℝ)^ε) →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2-ε) ≤ br (square K N) ∧
       (br (square K N):ℝ) ≤ (N:ℝ)^(9/4:ℝ) * (logSize N)^((1:ℝ)/2+ε)) := by
  let s := G.point symmetric
  have all (j r : ℕ) (_ : 1 ≤ j) (hr : 1 ≤ r) := s.overhead_ge j r hr
  have hb (j : ℕ) (hj : 1 ≤ j) := (h.bounds rate_pos.le all j hj).1
  have t := s.single_moment hc ht h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨A,hA,e⟩ := dyadic_lower.{u} labelFactor_pos
    have low := e s (shiftRuns s G.rank (G.site _).placement le_rfl le_rfl) (labels s (G.li _))
    exact fun x hx => h.universal rate_pos.le hA hB exp_pos_tripod
      (by norm_num [exponent,Tripod.gain]) hc all (fun j _ => low j) hu
      (normalized_substitution K le_rfl) (s.prefix_moment hc ht) hx
  · intro δ hd m hm hsave
    rw [dyadic] at hsave
    exact saving_forces_large_mean hb hc t hm (all m 1 hm le_rfl) hd
      ((mul_le_mul_iff_right₀ (exp_pos _)).mp hsave)
  · intro hs ε he
    have a := crop_sandwich rate_pos.le hB.le
      (show Monotone (fun n => (br (square K n):ℝ)) from
        fun _ _ h => Nat.cast_le.mpr (mm_crop K h h h).mono)
      (fun j _ => dyadic K j)
      (fun _ hd => subpolynomial_mean hb (fun j hj => all j 1 hj le_rfl) hc t hs hd) hu he
    rwa [show rate/log 2 = 9/4 by
      unfold rate; exact mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at a

end Geometry
end BorderRank
