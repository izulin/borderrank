import BorderRank.FlowModels
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

structure Data where
  g : Jet
  e : Jet
  p : Jet

def Calendar.data (l : Calendar) (n : ℕ) (r : ℝ) : Data :=
  ⟨(l.gj n r).mul (l.M n r 0)⁻¹,(l.ej n r).mul (l.M n r 0)⁻¹,
   (l.pJet n r).mul (l.M n r 0)⁻¹⟩

structure Regular (s : Scale) (d : Data) (r a k : ℝ) : Prop where
  radius : s.O 6400 r
  angle : s.O 6402 a
  kp : 0 < k
  small : s.O (-6399) k
  norm : d.g.val = 1
  slope : d.g.lin = -k
  heat : d.g.gen r = 0
  time : s.B k 254 d.g.tm
  quad : s.B k (-6370) d.g.quad
  tax : d.e.gen r ≤ -(s.p (-102)*k)
  fee : s.O 18 d.e.val
  lin : s.B k 22 d.e.lin
  tm : s.B k 255 d.e.tm
  rr : s.B k (-6366) d.e.quad
  base : s.B k 2 d.p.val
  first : s.B k (-6396) d.p.lin
  sec : s.B k (-12794) d.p.quad
  gain : d.p.tm+3*d.p.lin+r*d.p.quad = -k^2

theorem normalize {i : ℤ} (g : 0 < v) (e : s.B k i x) :
    s.B (k/v) i (v⁻¹*x) := by
  have t := e.scale v⁻¹
  rwa [abs_of_pos (inv_pos.mpr g),← div_eq_inv_mul] at t

namespace Region
variable (w : Region s l r n)
include w

theorem regular (ha : s.O 6402 a) :
    Regular s (l.data n r) r a (l.M n r 1/l.M n r 0) := by
  have v := w.Mp 0
  have f (j) (hj : j ≤ 5) := normalize v
    (w.Plocal hj (same _ _ _) (same _ _ _) w.low (le_refl (n:ℝ)))
  refine ⟨w.size,ha,div_pos (w.Mp _) v,w.ratio,?_,?_,?_,normalize v w.gjtm,
    normalize v w.gval2,?_,?_,normalize v w.eval1,normalize v w.ejtm,normalize v w.eval2,
    (f 0 (by decide)).up,(f 1 (by decide)).up,(f 2 (by decide)).up,?_⟩
  · simp only [Calendar.data,Jet.mul,Calendar.gj0,inv_mul_cancel₀ v.ne']
  · simp only [Calendar.data,Jet.mul,Calendar.gj1];ring
  · simp [Calendar.data,Jet.gen_mul,Calendar.gjgen]
  · simp only [Calendar.data,Jet.gen_mul]
    exact (mul_le_mul_of_nonneg_left w.ejgen (inv_pos.mpr v).le).trans_eq (by ring)
  · exact (cancelB v w.eval0).eq (by simp only [Calendar.data,Jet.mul];ring)
  · simp only [Calendar.data,Jet.mul,Calendar.pJet]
    ring

end Region

variable {d : Data} {L c W' f g p : ℝ}
structure Eval (s : Scale) (d : Data) (k L c W' g f p : ℝ) : Prop where
  main : s.B k 14 (g-d.g.atStep L c W')
  fee : s.B k 15 (f-d.e.atStep L c W')
  base : s.B k (-6800) (p-d.p.atStep L c W')

namespace Region
variable (w : Region s l r n)
include w

theorem applyJets (b : n ≤ m) (t : Kick s L c ((m:ℝ)-n))
    (hz : 0 ≤ r+(L+c)) :
    Eval s (l.data n r) (l.M n r 1/l.M n r 0) L c ((m:ℝ)-n)
      (l.M m (r+(L+c)) 0/l.M n r 0) (l.e m (r+(L+c))/l.M n r 0)
      (l.P m 0 m (r+(L+c))/l.M n r 0) := by
  have v := w.Mp 0
  refine ⟨(normalize v ((w.gjmodel t).diff.grow w.wgt)).eq ?_,
    (normalize v ((w.ejmodel t).diff.grow ((B.scalar 3).left w.wgt))).eq ?_,
    (normalize v (w.evalP b t hz)).eq ?_⟩ <;>
    simp only [Calendar.data,Jet.mul,Jet.atStep] <;> ring
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
