import BorderRank.BridgeWire
import OAI.LinearAlgebra.MatrixExponent.Prices.Space

/-! Extract a coordinate spectrum, normalized by the shared binary label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Bridge
open OAI.LinearAlgebra.MatrixExponent Real
variable {K : Type} [Field K]

theorem of_ordinary (h : Tripod.Arms)
    (P : Spectral.Tensor K (Fin 3) → ℝ) {D : ℝ}
    (hp : P ∈ Spectral.Tensor.ordinary K (Fin 3) D) (norm : P 2 = 1)
    (a : P (Spectral.Tensor.wire K 0 1 2) = h.X + h.Y)
    (b : P (Spectral.Tensor.wire K 1 2 2) = h.Y + h.Z)
    (c : P (Spectral.Tensor.wire K 0 2 2) = h.X + h.Z) :
    ∃ s : Spectrum K, Wires h s ∧
      ∀ T, logb 2 (max 1 (s.f T)) = P (tensor T) := by
  obtain ⟨d,_,f,hf,rfl⟩ := hp
  rw [Spectral.Tensor.values,map_ofNat,div_self (log_pos (by norm_num)).ne',mul_one] at norm
  subst d
  simp only [Spectral.Tensor.values,one_mul] at a b c
  refine ⟨spectrum f hf,wires f hf h a b c,?_⟩
  intro T
  change logb 2 (max 1 (f (tensor T))) = Spectral.Tensor.values 1 f (tensor T)
  by_cases zero : tensor T = 0
  · simp [zero,logb,Spectral.Tensor.values]
  rw [max_eq_right (Spectral.Tensor.value_one_le hf zero),Spectral.Tensor.values,one_mul]
  rfl

end BorderRank.Bridge
