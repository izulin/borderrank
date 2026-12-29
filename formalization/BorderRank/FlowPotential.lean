import BorderRank.FlowSkip
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

def Calendar.pJet (l : Calendar) (n : ℕ) (r : ℝ) : Jet :=
  ⟨l.P n 0 n r, l.P n 1 n r, -3*l.P n 1 n r-r*l.P n 2 n r-(l.M n r 1)^2/l.M n r 0,
    l.P n 2 n r⟩

namespace Region
variable (w : Region s l r n)
include w

theorem evalP {L c : ℝ} (b : n ≤ m) (t : Kick s L c ((m:ℝ)-n))
    (hz : 0 ≤ r+(L+c)) :
    s.B (l.M n r 1) (-6800) (l.P m 0 m (r+(L+c))-
      (l.pJet n r).atStep L c ((m:ℝ)-n)) := by
  have h := t.time
  have x := t.lin.sum t.quad
  have a : s.O 4000 (r+(L+c)-r) := x.up.eq (by ring)
  have i := w.space h a hz
  have d := w.Ptime b h
  have u := w.skip b h (j:=0) (d:=-7990) (k:=(l.M n r 1)^2/l.M n r 0)
    (fun _ hu hi => w.fee_err hu hi)
  have v := w.skip1 b h
  have y := w.skip2 b h
  have V := (w.Ptime1 b h le_rfl).sum v
  have Y := (w.Ptime2 b h le_rfl).sum y
  have a₁ := V.right x
  have a₂ := (Y.right t.lin.sq).right (B.scalar (1/2))
  have a₃ := (((B.scalar (-3)).left v).diff (w.size.left y)).right h
  have j := w.Plocal (j:=2) (by decide) h (same _ _ _) w.low le_rfl
  have a₄ := j.right ((t.lin.left t.quad).sum (t.quad.sq.left (B.scalar (1/2))))
  exact ((((((i.sum d).sum u).sum a₁).sum a₂).sum a₃).sum a₄).up.eq (by
    unfold Jet.atStep Calendar.pJet;dsimp;ring)

end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
