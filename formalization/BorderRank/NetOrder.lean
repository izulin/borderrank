import BorderRank.NetCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
variable [PseudoMetricSpace P] {a : Prices.Atlas K P} {A : Chart P α} {D : Chart P β}

namespace Price
open Spectral
variable [Fintype S] [DecidableEq S]
theorem mono' [Nontrivial S] (a : Prices.Atlas K P) (p : S → P) {f g : Spectral.Tensor K S}
    (e : f ≤ g) : a.price p f ≤ a.price p g := by
  obtain ⟨_,d,hd,u,hu,he⟩ := a.valid p
  rw [he]
  by_cases b : f = 0
  · rw [b]
    simpa [Spectral.Tensor.values] using Spectral.Tensor.values_nonneg hd.1 hu g
  have h := zero_lt_one.trans_le (Spectral.Tensor.value_one_le hu b)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log h (hu e)) (Real.log_nonneg (by norm_num))) hd.1

theorem mono [Nonempty S] (a : Prices.Atlas K P) (p : S → P) {f g : Spectral.Tensor K S}
    (e : f ≤ g) : a.price p f ≤ a.price p g := by
  let x := Sum.elim p p
  let _ := Prices.Atlas.sum_nontrivial S S
  change a.price (x ∘ Sum.inl) f ≤ a.price (x ∘ Sum.inl) g
  rw [a.place]
  exact mono' a x (Spectral.Tensor.place_mono _ e)

theorem mul [Nontrivial S] (a : Prices.Atlas K P) (p : S → P) (f g : Spectral.Tensor K S) :
    a.price p (f*g) ≤ a.price p f + a.price p g := by
  obtain ⟨_,d,hd,u,hu,he⟩ := a.valid p
  rw [he]
  by_cases b : f = 0
  · simp only [b,zero_mul,le_add_iff_nonneg_right]
    exact Spectral.Tensor.values_nonneg hd.1 hu g
  by_cases c : g = 0
  · simp only [c,mul_zero,le_add_iff_nonneg_left]
    exact Spectral.Tensor.values_nonneg hd.1 hu f
  have h := zero_lt_one.trans_le (Spectral.Tensor.value_one_le hu b)
  have t := zero_lt_one.trans_le (Spectral.Tensor.value_one_le hu c)
  unfold Spectral.Tensor.values
  rw [map_mul,Real.log_mul h.ne' t.ne',add_div,mul_add]

end Price
end BorderRank.Net
