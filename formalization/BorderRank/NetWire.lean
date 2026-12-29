import BorderRank.NetCost
import BorderRank.NetEdge

/-! Price of one site, a wire, and an ordinary three-site tensor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real
open scoped Classical
variable {K P α : Type} [Field K] [PseudoMetricSpace P]

theorem cost_one (a : Prices.Atlas K P) (p : P) [Fintype α] (f : α → K) :
    (Chart.one p α).cost a f = 0 := by
  apply a.collapsed
  intro i j
  exact dist_self p

theorem cost_explicit (A : Chart P α) [DecidableEq A.I] (a : Prices.Atlas K P)
    (f : α → K) : A.cost a f = a.price A.pos (Spectral.Tensor.ofRaw (A.repr f)) := by
  unfold Chart.cost
  congr 1

theorem cost_three (a : Prices.Atlas K P) (T : Tensor K) (v : Fin 3 → P) :
    (three T.shape v).cost a (flat T) = a.price v (Bridge.tensor T) := by
  let : DecidableEq (three T.shape v).I := inferInstanceAs (DecidableEq (Fin 3))
  exact cost_explicit (three T.shape v) a (flat T)

theorem cost_wire (a : Prices.Atlas K P) (p q : P) (α : Type) [Fintype α] :
    (wire p q α).cost a (equal K) = dist p q * logb 2 (Fintype.card α) := by
  let v : Unit ⊕ Unit → P := Sum.elim (fun _ => p) (fun _ => q)
  let : DecidableEq (wire p q α).I := inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  rw [cost_explicit]
  change a.price v (Spectral.Tensor.ofRaw ((wire p q α).repr (equal K))) = _
  refine (congrArg (a.price v) (repr_wire p q α)).trans ?_
  obtain ⟨D,d,_,f,hf,e⟩ := a.valid v
  have he := a.wire v (Sum.inl ()) (Sum.inr ())
  rw [e] at he ⊢
  change d * Spectral.Tensor.dist f (Sum.inl ()) (Sum.inr ()) = dist p q at he
  rcases (Fintype.card α).eq_zero_or_pos with hz|hp
  · simp [hz,wire_zero,Spectral.Tensor.values,logb]
  rw [Spectral.Tensor.values,Spectral.Tensor.price_wire f hf _ _ hp,
    log_rpow (Nat.cast_pos.mpr hp),← he,logb]
  ring

end BorderRank.Net
