import BorderRank.FlowSharp
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m i j : ℕ} {r t x z h k a v : ℝ}

variable {T b : ℝ}
namespace Hot
variable (u : Hot s b T r)
include u

theorem gs : s.B (Heat.G T r*T⁻¹) (-6370) (gJet T r).quad := by
  have p := B.self (s:=s) (mul_pos (G_pos u.tp r) (inv_pos.mpr u.tp)).le
  exact (sharp (u.params (m:=1) (a₀:=1) (by norm_num) (by norm_num)) u.inv.up
    (x:=Heat.G T r) p.up).2

theorem es :
    let j := (eJet b T r).mul (coeff b)
    s.B (Heat.G T r) 18 j.val ∧ s.B (Heat.G T r*T⁻¹) 22 j.lin ∧
      s.B (Heat.G T r*T⁻¹) (-6366) j.quad := by
  have z := B.self (s:=s) (inv_pos.mpr u.tp).le
  have h := sharp (u.params (m:=1+δ) (a₀:=1/2) (by norm_num [δ]) (by norm_num)) u.inv.up
    (x:=coeff b*(decay T*H T r)) (z:=Heat.G T r*T⁻¹) (u.large.mul z).up
  have d := sharp (u.params (m:=1+δ) (a₀:=1) (by norm_num [δ]) (by norm_num)) u.inv.up
    (x:=-coeff b*A*(decay T*Heat.G T r)) (z:=Heat.G T r*T⁻¹) (u.smallBound.mul z).up
  have p := sharp u.radialParam (u.inv.add u.other) u.pay
  refine ⟨((u.large.sum u.smallBound).sum u.radial).up.eq ?_,
    ((h.1.sum d.1).sum p.1).up.eq ?_,((h.2.sum d.2).sum p.2).up.eq ?_⟩ <;>
    simp only [eJet,hJet,dJet,pJet,Jet.mul,Jet.plus,Jet.single] <;> ring
end Hot

namespace Region
variable (w : Region s l r n)
include w

theorem hotW (hi : i ∈ l.I) : Hot s l.b (l.T n i) r :=
  ⟨w.win hi,w.invT hi,w.hot i hi⟩
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
