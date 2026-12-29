import BorderRank.NetOrder
import OAI.LinearAlgebra.MatrixExponent.Spectral.Path

/-! # The sum inequality for a fixed atlas placement -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real Finset
open scoped Classical
variable {K P α C S : Type} [Field K] [Fintype C] [PseudoMetricSpace P]

omit [PseudoMetricSpace P] in
theorem Chart.total_le (A : Chart P α) (f : α → K) (g : C → α → K)
    (e : ∀ x, f x = ∑ i, g i x) :
    Spectral.Tensor.ofRaw (A.repr f) ≤ ∑ i, Spectral.Tensor.ofRaw (A.repr (g i)) := by
  classical
  apply (Spectral.Raw.restriction_sum_iff (fun i => A.repr (g i)) (A.repr f) univ).mpr
  have h (i : C) : ∃ L : Spectral.Raw.Local (A.repr (g i)) (A.repr f),
      ∀ x, (A.repr (g i)).coeff x = (A.repr (g i)).applyLocal L x :=
    Spectral.Raw.Restricts.refl (A.repr (g i))
  choose L hL using h
  refine ⟨L,fun x => ?_⟩
  rw [← show (∑ i, (A.repr (g i)).coeff x) = ∑ i, (A.repr (g i)).applyLocal (L i) x from
    sum_congr rfl (fun i _ => hL i x)]
  change ∀ i, A.leg i at x
  simp only [repr,Spectral.Raw.coeff_ofTable]
  exact e _

variable [Nonempty C] [Fintype S] [DecidableEq S] [Nontrivial S]

theorem Price.sum_max (a : Prices.Atlas K P) (p : S → P) (f : C → Spectral.Tensor K S)
    (b : ℝ) (h : ∀ i, a.price p (f i) ≤ b) :
    a.price p (∑ i, f i) ≤ a.price p 2 * logb 2 (Fintype.card C) + b := by
  obtain ⟨_,d,hd,u,hu,hp⟩ := a.valid p
  rw [hp] at h ⊢
  have t : Spectral.Tensor.values d u 2 = d := by
    rw [Spectral.Tensor.values,map_ofNat,div_self (log_pos (by norm_num)).ne',mul_one]
  rw [t]
  have n : 1 ≤ (Fintype.card C:ℝ) := by exact_mod_cast Fintype.card_pos (α:=C)
  have x := zero_lt_one.trans_le n
  obtain ⟨i,_,he⟩ := univ.exists_max_image (fun i => u (f i)) univ_nonempty
  have upper : u (∑ i, f i) ≤ (Fintype.card C:ℝ)*u (f i) := by
    rw [map_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum he
  by_cases z : ∑ i, f i = 0
  · have hb := (Spectral.Tensor.values_nonneg hd.1 hu _).trans (h i)
    rw [z,Spectral.Tensor.values,map_zero,log_zero,zero_div,mul_zero]
    exact add_nonneg (mul_nonneg hd.1 (logb_nonneg (by norm_num) n)) hb
  have l := zero_lt_one.trans_le (Spectral.Tensor.value_one_le hu z)
  have r := l.trans_le upper
  have y := pos_of_mul_pos_right r x.le
  apply (mul_le_mul_of_nonneg_left ((logb_le_logb (by norm_num : (1:ℝ)<2) l r).mpr upper)
    hd.1).trans
  rw [logb_mul x.ne' y.ne',mul_add]
  exact add_le_add le_rfl (h i)

theorem Chart.price_sum (A : Chart P α) [Nontrivial A.I] (a : Prices.Atlas K P)
    (f : α → K) (g : C → α → K) (b : ℝ)
    (e : ∀ x, f x = ∑ i, g i x) (h : ∀ i, A.cost a (g i) ≤ b) :
    A.cost a f ≤ a.price A.pos 2 * logb 2 (Fintype.card C) + b :=
  (Price.mono a A.pos (A.total_le f g e)).trans
    (Price.sum_max a A.pos (fun i => Spectral.Tensor.ofRaw (A.repr (g i))) b h)

end BorderRank.Net
