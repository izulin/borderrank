import BorderRank.HeatMean
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {v k r h q : ℝ} {μ : Law Position} {L c V g e : Position → ℝ}
namespace Data
variable {p a : Jet} (d : Data s v r k h q p a)
include d

theorem pathwise {g e L c V F : ℝ} (hi : Kick s L c (h+V))
    (x : Jet.Models s v p g L c (h+V)) (y : Jet.Models s v a e L c (h+V))
    (hf : 0 ≤ F) (ho : 1-(e+q*exp (-2*V))/g ≤ F) :
    1-(a.val+q) + drift (a.val+q) a.val q k a.lin g e L V -
      10000*toll v (s.p 320) (k*L) (V-k*L/2) ≤ F := by
  have m := d.slope y hi.lin
  have u := d.sq.right hi.lin
  have hg : s.B v 1850 (g-1+k*L) := by
    have t := x.firstOrder hi
    rw [d.lp,d.vp] at t
    exact t.up.eq (by ring)
  have t := (d.smallF.left hg).diff (y.firstOrder hi)
  have b := ((d.smallQ.left (u.right (d.ks.left hi.lin))).right (B.scalar (1/2)))
  have a₁ := quotient (s := s) (q := q) (g := g) (j := a.val) (f := a.val+q)
    (D := (a.val+q)*(g-1)-(e-a.val)+q*(k*L-(k*L)^2/2))
    (y := V-k*L/2) (e := e) rfl d.vs u.up m hg
    (by
      have z := (d.smallF.left (x.firstOrder hi)).diff (y.firstOrder hi)
      rw [d.lp,d.vp] at z
      exact (z.diff b).up.eq (by ring)) d.qp
    (by linarith [d.low,d.price]) (by linarith [d.low,d.qp])
    hf (by rw [show -(k*L+2*(V-k*L/2)) = -2*V by ring];exact ho) rfl rfl
  unfold drift
  linarith only [a₁]

theorem meanDrift (hm : Moments s μ r k h L c V)
    (hg : ∀ z, Kick s (L z) (c z) (h+V z) → Jet.Models s v p (g z) (L z) (c z) (h+V z))
    (he : ∀ z, Kick s (L z) (c z) (h+V z) → Jet.Models s v a (e z) (L z) (c z) (h+V z)) :
    s.B v 636 ((μ.expect fun z =>
      drift (a.val+q) a.val q k a.lin (g z) (e z) (L z) (V z)) + h*a.gen r) := by
  have ex : ∃ z, Kick s (L z) (c z) (h+V z) := by
    by_contra! ne
    have u : μ.expect (fun _ => 1) ≤ μ.expect (fun _ => 0) :=
      Law.mono_on hm.path fun z hz => (ne z hz).elim
    norm_num at u
  obtain ⟨z,hz⟩ := ex
  have a₁ := meanJet hm d.ks d.rs d.hh hg
  rw [d.lp,d.gp,d.vp] at a₁
  have a₂ := meanJet hm d.ks d.rs d.hh he
  have a₃ := ((B.scalar 2).left d.smallQ).left (hm.price.inflate d.kv)
  have a₄ := (((d.smallQ.left (d.sq.right d.ks)).right (B.scalar (1/2))).right hm.square)
  have a₅ := (d.ks.left ((d.smallJ.neg.left d.sq).diff (he z hz).lin)).right hm.square
  have l := (d.smallF.left a₁).diff a₂
  have t := (a₃.diff a₄).sum a₅
  apply ((l.sum t).up).eq
  simp only [drift,Law.expect_add,Law.expect_sub,Law.expect_mul,Law.expect_const]
  ring

theorem advance (hm : Moments s μ r k h L c V)
    (pays : ∀ z, Kick s (L z) (c z) (h+V z) →
      Jet.Models s v p (g z) (L z) (c z) (h+V z) ∧
      Jet.Models s v a (e z) (L z) (c z) (h+V z))
    {F : Position → ℝ} (hf : ∀ z, 0 ≤ F z)
    (ho : ∀ z, Kick s (L z) (c z) (h+V z) → 1-(e z+q*exp (-2*V z))/g z ≤ F z) :
    1-(a.val+q) ≤ μ.expect F := by
  let f z := drift (a.val+q) a.val q k a.lin (g z) (e z) (L z) (V z)
  let t z := 10000*toll v (s.p 320) (k*L z) (V z-k*L z/2)
  have z : μ.expect (fun z => 1-(a.val+q)+f z-t z) ≤ μ.expect F := by
    exact Law.mono_on hm.path fun z hz =>
      d.pathwise hz (pays z hz).1 (pays z hz).2 (hf z) (ho z hz)
  rw [Law.expect_sub,Law.expect_add,Law.expect_const] at z
  have a₁ : s.B v 636 (μ.expect f+h*a.gen r) :=
    d.meanDrift hm (fun z hz => (pays z hz).1) (fun z hz => (pays z hz).2)
  have a₂ : s.B v 636 (μ.expect t) := (d.tollExpected hm).up
  have b : 2*s.p 636 ≤ s.p 740*s.p (-103) := by
    rw [s.product]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (s.pp _).le) (s.grow _)
  have u := mul_le_mul_of_nonneg_left d.ga ((s.pp _).trans_le d.hl).le
  have l := mul_le_mul_of_nonneg_right d.hl (mul_nonneg (s.pp (-103)).le d.vn)
  linarith only [u,z,l,abs_le.mp a₁.le,abs_le.mp a₂.le,mul_le_mul_of_nonneg_right b d.vn]
end Data
end BorderRank.Tripod.Capped.Heat
