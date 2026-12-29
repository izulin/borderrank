import BorderRank.NetWire

/-! A linear map built from local factors and auxiliary tensors. The
auxiliary tensors can carry messages between the sites of the main input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Finset Real
open scoped Classical
variable {P α β γ K : Type} [Field K] {A : Chart P α} {D : Chart P β}
    {k l : β → α → K}

theorem Factors.pre {B : Chart P γ} (f : γ → α)
    (vis : ∀ p x y, B.sees p x y → A.sees p (f x) (f y)) (h : Factors A D k) :
    Factors B D (fun x y => k x (f y)) := by
  induction h with
  | loc p h => exact .loc p fun x x' y y' a b => h _ _ _ _ a (vis _ _ _ b)
  | mul _ _ l r => exact l.mul r

variable [PseudoMetricSpace P]

def Relay (a : Prices.Atlas K P) (A : Chart P α) (D : Chart P β)
    (k : β → α → K) (L : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : Chart P S) (f : S → K) (g : β → α × S → K),
    B.cost a f ≤ L ∧ Factors (A.join B) D g ∧ ∀ x y, k x y = ∑ z, g x (y,z)*f z

namespace Relay
variable {a : Prices.Atlas K P} {M L : ℝ}

theorem plain (h : Factors A D k) : Relay a A D k 0 := by
  let p := A.pos (Classical.arbitrary _)
  refine ⟨Unit,inferInstance,Chart.one p Unit,fun _ => 1,fun x y => k x y.1,
    (cost_one ..).le,Factors.pre Prod.fst (fun _ _ _ e => ((Chart.visible ..).mp e).1) h,?_⟩
  intro x y
  simp

theorem paid (h : Relay a A D k L) (le : L ≤ M) : Relay a A D k M := by
  obtain ⟨S,_,B,f,g,hB,hg,eq⟩ := h
  exact ⟨S,inferInstance,B,f,g,hB.trans le,hg,eq⟩

theorem congr (h : Relay a A D k L) (e : ∀ x y, k x y = l x y) : Relay a A D l L :=
  (funext fun x => funext (e x) : k=l) ▸ h

end Relay
end BorderRank.Net
