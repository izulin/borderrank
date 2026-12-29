import BorderRank.FlowInitial

/-! From one local phase to the global anisotropic heat strategy.
The case split uses the earliest deadline in a maximizing subset. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

theorem policies (step : Advance) : Rect.Policies := by
  intro L U hL hU
  obtain ⟨k,rfl,rfl⟩ := Constants.choose L U hL hU
  refine ⟨k.B₀,k.C,by linarith [k.base,k.large],k.cl,?_⟩
  intro w g p q h J M R S H d Λ α o hd hm l s c f a b m n
  let t : Board := ⟨k,w,g,J,M,R,S,H,d,Λ,α,p,q,h,hd,hm,l,s,c,f,a,b,m,n⟩
  obtain ⟨K,hK⟩ := t.hasOrder
  refine ⟨t.best K,t.start K o,t.one K,?_⟩
  intro u x _ pos
  obtain ⟨I,z⟩ := live pos
  obtain ⟨i,hi,hmax⟩ := exists_max_image I id z.good.1
  have y : Earliest t K u x I i := ⟨z,hi,hmax⟩
  by_cases e : t.emergencyAt u x i
  · exact Or.inl (Or.inr ⟨i,y.belongs,e⟩)
  rcases le_total (2*t.T x i) (3*t.b) with h|h
  · refine Or.inl (Or.inl ⟨i,y.belongs,?_⟩)
    rw [mul_assoc 2 k.B₀]
    exact y.stopping e h
  obtain ⟨j,pj,bj,ej,vj,zj⟩ := y.clock e
  obtain ⟨v,hv,nv,start⟩ := y.step step hK e h vj zj
  exact Or.inr ⟨j,v,pj,bj,ej,hv,nv,start⟩
end BorderRank.Tripod.Capped.Rect.HeatFlow
