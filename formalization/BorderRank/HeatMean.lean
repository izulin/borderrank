import BorderRank.HeatRatio
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {v k r h : ℝ} {μ : Law Position} {L c V g : Position → ℝ}

theorem average {P : Position → Prop} {i : ℤ} (ha : μ.All P)
    (h : ∀ z, P z → s.B v i (g z)) : s.B v i (μ.expect g) := by
  unfold Scale.B
  rw [abs_le]
  constructor
  · rw [← μ.expect_const (-(s.p i*v))]
    exact Law.mono_on ha fun z hz => (abs_le.mp (h z hz).le).1
  rw [← μ.expect_const (s.p i*v)]
  exact Law.mono_on ha fun z hz => (abs_le.mp (h z hz).le).2

theorem meanJet (hm : Moments s μ r k h L c V) (hk : s.O (-6300) k)
    (hr : s.O 6400 r) (hh : s.O 750 h) {p : Jet}
    (hg : ∀ z, Kick s (L z) (c z) (h+V z) → Jet.Models s v p (g z) (L z) (c z) (h+V z)) :
    s.B v 633 (μ.expect g - (p.val + h*p.gen r - p.lin*(2*h*k*r))) := by
  have t := average (g := fun z => g z - p.atStep (L z) (c z) (h+V z)) hm.path
    (fun z hz => (hg z hz).diff)
  have ex : ∃ z, Kick s (L z) (c z) (h+V z) := by
    by_contra! ne
    have u : μ.expect (fun _ => 1) ≤ μ.expect (fun _ => 0) :=
      Law.mono_on hm.path fun z hz => (ne z hz).elim
    norm_num at u
  obtain ⟨z,hz⟩ := ex
  have j := hg z hz
  have a := j.lin.right (hm.first.sum hm.second)
  have ub := hm.price.erase hk
  have cc := ((hh.left hk.sq).left hr).right (B.scalar (1/2))
  have b := j.tm.right (ub.diff cc)
  have d := (j.quad.right hm.square).right (B.scalar (1/2))
  simp only [Jet.atStep,Law.expect_sub,Law.expect_add,Law.expect_const,
    Law.expect_mul,Law.expect_div] at t
  exact (((t.sum (a.sum b)).sum d).up).eq (by unfold Jet.gen;ring)

def drift (f j q k i g e L V : ℝ) :=
  f*(g-1) - (e-j) + (2*q)*V - (q*k^2/2)*L^2 + (k*(-j*k-i))*L^2

structure Data (s : Scale) (v r k h q : ℝ) (p a : Jet) : Prop where
  kn : 0 ≤ k
  kv : k ≤ v
  ks : s.O (-6300) k
  vs : s.O (-6290) v
  rs : s.O 6400 r
  hl : s.p 740 ≤ h
  hh : s.O 750 h
  vp : p.val = 1
  lp : p.lin = -k
  gp : p.gen r = 0
  ga : a.gen r ≤ -(s.p (-103)*v)
  qp : 0 ≤ q
  low : -1/10 ≤ a.val
  price : a.val+q ≤ 1

namespace Data
variable {p a : Jet} {q : ℝ} (d : Data s v r k h q p a)
include d

theorem vn : 0 ≤ v := d.kn.trans d.kv
theorem sq : s.B v 0 k := (B.self d.kn).inflate d.kv
theorem smallQ : s.O 1 q := B.scalar _ (by rw [abs_le];constructor <;> linarith [d.qp,d.price,d.low])
theorem smallJ : s.O 1 a.val := B.scalar _ (by rw [abs_le];constructor <;> linarith [d.qp,d.price,d.low])
theorem smallF : s.O 1 (a.val+q) := B.scalar _ (by rw [abs_le];constructor <;> linarith [d.qp,d.price,d.low])
theorem slope {x L c w : ℝ} (b : Jet.Models s v a x L c w) (hl : s.O 3960 L) :
    s.B v 4150 ((-a.val*k-a.lin)*L) :=
  ((((d.smallJ.neg.left d.sq).diff b.lin).right hl).up)

theorem tollExpected (hm : Moments s μ r k h L c V) :
    s.B v 540 (μ.expect fun z => 10000*toll v (s.p 320) (k*L z) (V z-k*L z/2)) := by
  have x := hm.square.sum (((B.scalar 2).left d.hh).left d.rs)
  have e := (d.sq.right d.ks).right x
  have t := (B.pwr s (-320)).left e
  have u := (B.pwr s 320).left (hm.cancel.inflate d.kv)
  have l := (B.scalar 10000).left (((B.self d.vn).sum t).sum u)
  apply (l.up).eq
  rw [Law.expect_mul]
  simp only [toll,mul_pow,Law.expect_add,Law.expect_const,Law.expect_mul,one_div,Scale.invP]
  ring

end Data
end BorderRank.Tripod.Capped.Heat
