import BorderRank.NetRelayCost

/-! One wire transmits a readable index. It also implements a
composition of two linear maps through a specified message alphabet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Finset Real
open scoped Classical
variable {P α β γ K : Type} [Field K] [PseudoMetricSpace P]
    {a : Prices.Atlas K P} {A : Chart P α} {D : Chart P β}
    {L : ℝ} {p q : P} [Fintype γ]

theorem Relay.copy {g : β → α × γ → K} (h : Relay a (A.join (Chart.one q γ)) D g L)
    (read : α → γ) (vis : ∀ x y, A.sees p x y → read x = read y) :
    Relay a A D (fun x y => g x (y,read y)) (L+dist p q*logb 2 (Fintype.card γ)) := by
  have u : Relay a (A.join (wire p q γ)) D (fun x y => g x (y.1,y.2.2)) L := by
    refine h.pre (fun y : α × γ × γ => (y.1,y.2.2)) ?_
    intro i x y e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    exact (A.visible _).mpr ⟨l,((Chart.visible ..).mp r).2⟩
  have v : Factors (A.join (wire p q γ)) D (fun _ y => (point (read y.1) y.2.1 : K)) := by
    refine .loc p ?_
    intro x x' y y' _ e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    rw [vis _ _ l,seeOne ((Chart.visible ..).mp r).1]
  have t := (Relay.plain v).mul u
  rw [zero_add] at t
  exact t.tx.congr fun x y => point_sum (read y) (fun i => g x (y,i))

theorem Relay.message (inner : α → γ → K) (outer : β → α → γ → K)
    (left : ∀ y y', A.sees p y y' → inner y = inner y')
    (right : ∀ x x' y y', D.sees q x x' → A.sees q y y' → outer x y = outer x' y') :
    Relay a A D (fun x y => ∑ i, inner y i * outer x y i)
      (dist p q*logb 2 (Fintype.card γ)) := by
  have u : Factors (A.join (wire p q γ)) D (fun _ y => inner y.1 y.2.1) := by
    refine .loc p ?_
    intro x x' y y' _ e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    rw [left _ _ l,seeOne ((Chart.visible ..).mp r).1]
  have v : Factors (A.join (wire p q γ)) D (fun x y => outer x y.1 y.2.2) := by
    refine .loc q ?_
    intro x x' y y' e' e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    rw [right _ _ _ _ e' l,seeOne ((Chart.visible ..).mp r).2]
  simpa only [zero_add] using (Relay.plain (a:=a) (u.mul v)).tx

end BorderRank.Net
