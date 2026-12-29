import BorderRank.NetRelay
import BorderRank.NetProduct

/-! Combining auxiliary inputs and applying the assembled network. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BorderRank.Net.Relay
open OAI.LinearAlgebra.MatrixExponent Finset Real
open scoped Classical
variable {P α β γ K : Type} [Field K] [PseudoMetricSpace P] {a : Prices.Atlas K P}
    {A : Chart P α} {D : Chart P β} {B : Chart P γ}
    {k l : β → α → K} {L M : ℝ}

theorem cost [Fintype α] (h : Relay a A D k L) {f : α → K} {g : β → K}
    (e : ∀ x, g x = ∑ y, k x y*f y) :
    D.cost a g ≤ A.cost a f + L := by
  obtain ⟨S,_,B,w,t,hB,local',eq⟩ := h
  refine (local'.cost a ?_).trans ((cost_join A B a f w).trans (add_le_add le_rfl hB))
  intro x
  rw [e,Fintype.sum_prod_type]
  simp only [pair,eq,sum_mul]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  ring

theorem pre (h : Relay a A D k L) (f : γ → α)
    (vis : ∀ p x y, B.sees p x y → A.sees p (f x) (f y)) :
    Relay a B D (fun x y => k x (f y)) L := by
  obtain ⟨S,_,C,w,t,hC,local',eq⟩ := h
  refine ⟨S,inferInstance,C,w,fun x y => t x (f y.1,y.2),hC,?_,fun x y => eq x (f y)⟩
  apply Factors.pre _ _ local'
  intro p x y e
  obtain ⟨u,v⟩ := (B.visible C).mp e
  exact (A.visible C).mpr ⟨vis _ _ _ u,v⟩

theorem mul (h : Relay a A D k L) (g : Relay a A D l M) :
    Relay a A D (fun x y => k x y * l x y) (L+M) := by
  obtain ⟨S,_,C,w,t,hC,locC,eq⟩ := h
  obtain ⟨T,_,E,v,u,hE,locE,ep⟩ := g
  refine ⟨S × T,inferInstance,C.join E,pair w v,
    fun x y => t x (y.1,y.2.1) * u x (y.1,y.2.2),
    (cost_join C E a w v).trans (add_le_add hC hE),?_,?_⟩
  · apply Factors.mul
    · refine Factors.pre (fun y : α × S × T => (y.1,y.2.1)) ?_ locC
      intro p x y e
      obtain ⟨l,r⟩ := (A.visible _).mp e
      exact (A.visible C).mpr ⟨l,((C.visible E).mp r).1⟩
    refine Factors.pre (fun y : α × S × T => (y.1,y.2.2)) ?_ locE
    intro p x y e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    exact (A.visible E).mpr ⟨l,((C.visible E).mp r).2⟩
  intro x y
  dsimp only
  rw [eq,ep,Fintype.sum_prod_type,sum_mul_sum]
  exact Fintype.sum_congr _ _ (fun _ => Fintype.sum_congr _ _ fun _ => mul_mul_mul_comm ..)

theorem feed [Fintype γ] {g : β → α × γ → K}
    (h : Relay a (A.join B) D g L) (w : γ → K) :
    Relay a A D (fun x y => ∑ i, g x (y,i) * w i) (L+B.cost a w) := by
  obtain ⟨S,_,C,v,t,hC,locC,eq⟩ := h
  refine ⟨S × γ,inferInstance,C.join B,pair v w,fun x y => t x ((y.1,y.2.2),y.2.1),
    (cost_join C B a v w).trans (add_le_add hC le_rfl),?_,?_⟩
  · refine Factors.pre (fun y : α × S × γ => ((y.1,y.2.2),y.2.1)) ?_ locC
    intro p x y e
    obtain ⟨l,r⟩ := (A.visible _).mp e
    obtain ⟨m,n⟩ := (C.visible B).mp r
    exact ((A.join B).visible C).mpr ⟨(A.visible B).mpr ⟨l,n⟩,m⟩
  intro x y
  simp only [eq,Fintype.sum_prod_type,pair,sum_mul,mul_assoc]
  exact sum_comm

theorem tx [Fintype γ] {p q : P} {g : β → α × γ × γ → K}
    (h : Relay a (A.join (wire p q γ)) D g L) :
    Relay a A D (fun x y => ∑ i, g x (y,i,i)) (L+dist p q*logb 2 (Fintype.card γ)) := by
  have t := h.feed (equal K)
  rw [cost_wire] at t
  exact t.congr fun x y => by simp [Fintype.sum_prod_type,equal,mul_ite]

end BorderRank.Net.Relay
