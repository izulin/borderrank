import BorderRank.FlowDist
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale Steering GoodPath
open Shape (Direction)


namespace MotionProof
variable {s : Scale} {g : Direction} {y d : Triple} {k h a b ε : ℝ} {μ : Law Position}
  {x : Position}


structure Rates (s : Scale) (g : Direction) (y : Triple) (k h a b : ℝ) : Prop where
  cap : 1 ≤ s.q*g.c
  cent : total y = 0
  rad : dist g.z y ≤ s.p 6400
  pos : 0 ≤ k
  small : s.O (-6399) k
  low : s.p 740 ≤ h
  high : h ≤ s.p 750
  ha : s.B k 80 a
  hb : s.B k 80 b

structure Draw (s : Scale) (g : Direction) (y : Triple) (k h a b : ℝ)
    (d : Triple) (x : Position) (ε : ℝ) (μ : Law Position) : Prop
    extends Rates s g y k h a b where
  bias : s.B k 3295 ‖d‖
  nn : 0 ≤ ε
  tiny : ε ≤ k
  est : Estimates g.z (phaseK g.c) h ε d x μ

def radial (z y : Triple) : Triple := fun i => y i / (2*z i)

def angular (z y : Triple) : Triple := (2:ℝ) • (arm z*y) - (1/2:ℝ) • radial z y

theorem r_eq (z y X : Triple) : shiftR z y X = dot (radial z y) X := by
  simp only [shiftR,met,radial,dot,Fin.sum_univ_three]
  ring

theorem a_eq (z y X : Triple) : shiftA z y X = dot (angular z y) X := by
  have e := r_eq z y X
  unfold shiftR at e
  simp only [shiftA,an,angular,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    dot] at e ⊢
  linarith only [e]

theorem ar_bound (g : Direction) (i : Fin 3) : |arm g.z i| ≤ 1 := by
  rw [arm,abs_le]
  constructor <;> linarith only [price_le g (i+1),price_le g (i+2),
    g.price_nonneg (i+1),g.price_nonneg (i+2),price_le g i,g.price_nonneg i]

theorem dot_bound {i j : ℤ} {v w : Triple} (hv : s.O i ‖v‖) (hw : s.O j ‖w‖) :
    s.O (1+i+j) (dot v w) :=
  (((B.scalar (s:=s) 3).left hv).left hw).dom ((dot_le _ _).trans (le_abs_self _))

theorem norm_coord {i : ℤ} {v : Triple} (hv : s.O i ‖v‖) (j : Fin 3) : s.O i (v j) :=
  hv.dom ((coord_le v j).trans (le_abs_self _))

namespace Rates
variable (r : Rates s g y k h a b)
include r

theorem h₀ : 0 < h := (s.pp _).trans_le r.low

theorem dur : s.O 750 h := B.of_pos r.h₀.le r.high

theorem phase : s.O 5 (phaseK g.c) := by
  have h₁ : 1/g.c ≤ s.q := (div_le_iff₀ g.pos).mpr r.cap
  have h₂ := B.of_pos (one_div_pos.mpr g.pos).le (show 1/g.c ≤ s.p 1 by rwa [s.first])
  exact ((B.scalar (s:=s) (10^23)).left h₂.sq.sq).eq (by unfold phaseK;ring)

theorem size : s.O 3201 ‖y‖ := by
  have h₁ : s.p 3200 * s.p 3200 = s.p 6400 := s.product _ _
  have h₂ : ‖y‖ ≤ 2*s.p 3200 := by
    nlinarith only [r.rad,dist_low g y,h₁,s.pp 3200]
  exact B.of_pos (norm_nonneg _) (h₂.trans
    (by linarith only [s.pp 3200,show 10^40*s.p 3200 ≤ s.p 3201 from s.grow _]))

theorem radius : s.O 3202 ‖radial g.z y‖ := by
  apply B.of_pos (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (s.pp _).le).mpr
  intro i
  have hi : 1 ≤ s.q * (2*g.z i) := by
    linarith only [mul_le_mul_of_nonneg_left (g.lower i) s.pos.le,r.cap]
  rw [radial,norm_eq_abs,abs_div,abs_of_pos (show 0 < 2*g.z i by linarith [g.positive i]),
    div_le_iff₀ (show 0 < 2*g.z i by linarith [g.positive i]),
    ← show s.p 3201 * s.p 1 = s.p 3202 from s.product _ _,s.first,mul_assoc]
  exact ((coord_le y i).trans ((le_abs_self _).trans r.size.abs)).trans
    (le_mul_of_one_le_right (s.pp _).le hi)

theorem angle : s.O 3203 ‖angular g.z y‖ := by
  apply B.of_pos (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  have h₂ := (le_abs_self _).trans r.radius.abs
  have h₁ := (arm_le g y).trans ((le_abs_self _).trans r.size.abs)
  norm_num [norm_smul]
  linarith only [h₁,h₂,s.mono (show (3201:ℤ) ≤ 3202 by decide),s.pp 3202,
    show 10^40*s.p 3202 ≤ s.p 3203 from s.grow _]

end Rates

namespace Draw
variable (r : Draw s g y k h a b d x ε μ)
include r

theorem dsmall : s.O (-3104) ‖d‖ := r.bias.erase r.small

theorem eps : s.B k 0 ε := by
  rw [Scale.B,s.zero,one_mul,abs_of_nonneg r.nn]
  exact r.tiny

theorem cross (i j : Fin 3) :
    s.O 383 (μ.expect (fun z => stepShape g.z x z i*stepShape g.z x z j) -
      ((if i=j then 2*g.z i else 0)-2*g.z i*g.z j)*h) := by
  have hr : s.O 375 (√h) := by
    apply B.of_pos (sqrt_nonneg _)
    rw [sqrt_le_iff]
    exact ⟨(s.pp _).le,by rw [sq,s.product];exact r.high⟩
  have he := r.eps.erase r.small
  have hb := r.phase.left ((hr.sum (r.dur.sq.left r.dsmall)).sum (r.dur.sq.left he))
  exact (hb.up (j:=383)).dom ((r.est.cross i j).trans (le_abs_self _))

theorem first (i : Fin 3) :
    s.O (-3090) (μ.expect (fun z => stepShape g.z x z i)-2*h*d i) := by
  have hb := r.phase.left ((r.dsmall.sum (r.dur.left r.dsmall.sq)).sum (r.eps.erase r.small))
  exact (hb.up (j:=-3090)).dom ((r.est.mean i).trans (le_abs_self _))

theorem price :
    s.B k 205 (phaseK g.c * (‖d‖^2 + h^2*‖d‖^4 + ε)) := by
  have h₂ : s.B k 191 (‖d‖^2) := by rw [sq]; exact r.bias.right r.dsmall
  have h₄ : s.B k (-4517) (h^2*‖d‖^4) := (r.dur.sq.left (h₂.right r.dsmall.sq)).eq (by ring)
  exact (r.phase.left ((h₂.sum h₄).sum r.eps)).up

theorem mean_price :
    s.B k 205 (μ.expect (stepPrice g.z h x) + 4*h*dot (arm g.z*d) d) := by
  apply r.price.dom
  exact (r.est.price.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
    (zero_le_one.trans (phaseK_ge g)))).trans (le_abs_self _)

theorem price_le_one : |μ.expect (stepPrice g.z h x)| ≤ 1 := by
  have hb := r.mean_price.erase r.small
  have ha : s.O (-3104) ‖arm g.z*d‖ :=
    r.dsmall.dom ((le_abs_self _).trans (by simpa using arm_le g d))
  have u := ((B.scalar (s:=s) 4).left r.dur).left (dot_bound ha r.dsmall)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hb.short,abs_le.mp u.short]

theorem path : μ.All (fun z =>
    let X := stepShape g.z x z
    s.O 3960 (shiftR g.z y X) ∧ s.O 3960 (shiftA g.z y X) ∧
    s.O 1520 (dist g.z X) ∧ s.O 1520 (skew g.z X) ∧
    s.O 759 (depth g.z z-depth g.z x)) := by
  apply all_imp r.est.path
  intro z hz
  let X := stepShape g.z x z
  have hi : s.O 755 (phaseK g.c*h) := r.phase.left r.dur
  have hx : s.O 755 ‖X‖ := B.of_pos (norm_nonneg _) (hz.1.trans ((le_abs_self _).trans hi.abs))
  have hv : s.O 755 (stepPrice g.z h x z) := B.of_abs (hz.2.trans ((le_abs_self _).trans hi.abs))
  have hR : s.O 1512 (dist g.z X) := by
    apply (((B.scalar (s:=s) 3).left (B.pwr s 1)).left hx.sq).dom
    rw [abs_of_nonneg (dist_nonneg g X),s.first]
    exact (dist_upper g X r.cap s.one).trans (le_abs_self _)
  have hA := ((B.scalar (s:=s) 10).left hR).dom ((skew_le g X).trans (le_abs_self _))
  exact ⟨((dot_bound r.radius hx).up (j:=3960)).eq (r_eq _ _ _),
    ((dot_bound r.angle hx).up (j:=3960)).eq (a_eq _ _ _),hR.up,hA.up,((hv.sum r.dur).up (j:=759)).eq
      (by rw [stepPrice,dot_sub,sub_add_cancel];rfl)⟩

end Draw
end MotionProof
end BorderRank.Tripod.Capped.Rect.HeatFlow
