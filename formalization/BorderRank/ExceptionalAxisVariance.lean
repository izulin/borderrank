import BorderRank.ExceptionalAxesEstimates

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000


/-! A second moment bound retaining the leading martingale variance.
For each coordinate the first heading contributes a bounded error. -/
namespace Variance
variable {g : Shape.Direction} {d : Triple} {r : ℕ} {x y : Size} {h ε : ℝ}

theorem one (s : Rect.Schedule g (r:=r) x y d h ε)
    (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h)
    (p : Position) (i : Fin 3) :
    (Move.run (s.first++s.rest) p).expect (fun z => Rect.stepShape g.z p z i^2) ≤
      2*h+Rect.phaseK g.c*(1+h^2*‖d‖^2) := by
  let K := Rect.phaseK g.c
  have hz := s.error_le.trans he
  rw [Move.run_append]
  have step (q : Position) (hq : ‖Rect.stepShape g.z p q‖ ≤ 26*Rect.R g) :
      (Move.run s.rest q).expect (fun z => Rect.stepShape g.z p z i^2) ≤
      2*h+K*(1+h^2*‖d‖^2) := by
    let M := fun u : Tracked => u.M i
    let E := fun u : Tracked => Rect.stepShape g.z q u.pos i - M u
    have hm : (Move.proxy s.rest q).expect (fun u => (M u)^2) ≤ h := by
      have hv := (Move.moment_walk s.rest ⟨q,0⟩ i).1
      rw [s.more.time] at hv
      simpa [M,Move.proxy] using hv.trans (by simpa using s.time_le : ((0:Triple) i)^2+s.t ≤ h)
    have hE : (Move.proxy s.rest q).expect (fun u => (E u)^2) ≤
        Rect.R g^2*10^15*(h^2*‖d‖^2+s.δ) := s.more.shape_square hd hz hs hh s.time_le q i
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((coord_le _ i).trans hq) 2
    rw [sq_abs] at h₁
    have h₂ (u : Tracked) : Rect.stepShape g.z p u.pos i^2 ≤
        2*M u^2 + 4*E u^2 + 4*(26*Rect.R g)^2 := by
      rw [Rect.shape_split _ p q u.pos,Pi.add_apply]
      unfold E
      linarith only [h₁,sq_nonneg (2*M u - (Rect.stepShape g.z p q i + Rect.stepShape g.z q u.pos i)),
        sq_nonneg (Rect.stepShape g.z p q i - (Rect.stepShape g.z q u.pos i - M u))]
    rw [← proxy_expect]
    apply ((Move.proxy s.rest q).mono h₂).trans
    rw [Law.expect_add,Law.expect_add,Law.expect_mul,Law.expect_mul,Law.expect_const]
    change _ ≤ 2*h + 10^23 * Rect.R g^2 * _
    linarith only [hm,hE,mul_le_mul_of_nonneg_left hz (sq_nonneg (Rect.R g)),
      sq_nonneg (Rect.R g),sq_nonneg (Rect.R g*h*‖d‖)]
  exact (Law.mono_on (s.one_path p) (g:=fun _ => 2*h+K*(1+h^2*‖d‖^2)) step).trans
    (Law.expect_const _ _).le

theorem cauchy (v u : Triple) : dot v u ^2 ≤ dot v v * dot u u := by
  unfold dot
  linarith only [sq_nonneg (v 0*u 1-v 1*u 0),sq_nonneg (v 0*u 2-v 2*u 0),
    sq_nonneg (v 1*u 2-v 2*u 1)]

theorem contraction (g : Shape.Direction) (d : Triple) :
    dot (Rect.arm g.z*d) (Rect.arm g.z*d) ≤ dot d d := by
  have hl (i : Fin 3) : (Rect.arm g.z*d) i * (Rect.arm g.z*d) i ≤ d i*d i := by
    have hi : |Rect.arm g.z i| ≤ 1 := by
      rw [Rect.arm,abs_le]
      constructor <;> linarith only [Rect.price_le g (i+1),Rect.price_le g (i+2),
        g.price_nonneg (i+1),g.price_nonneg (i+2),Rect.price_le g i,g.price_nonneg i]
    rw [← sq,← sq,← sq_abs,← sq_abs (d i),Pi.mul_apply,abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (abs_nonneg _) hi) _
  exact add_le_add (add_le_add (hl 0) (hl 1)) (hl 2)

theorem trace (s : Rect.Schedule g (r:=r) x y d h ε)
    (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h) (p : Position) :
    (Move.run (s.first++s.rest) p).expect
      (fun z => dot (Rect.stepShape g.z p z) (Rect.stepShape g.z p z)) ≤
        6*h+3*Rect.phaseK g.c*(1+h^2*‖d‖^2) := by
  simp only [dot,← sq,Law.expect_add]
  linarith only [one s hd hs he hh p 0,one s hd hs he hh p 1,one s hd hs he hh p 2]

theorem price (s : Rect.Schedule g (r:=r) x y d h ε) {v : Pt}
    (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h)
    (half : dot d d ≤ ‖v‖^2/2) (p : Position) :
    (Move.run (s.first++s.rest) p).expect (fun z => cash g.z h p z ^2) ≤
      100*h*‖v‖^2 + (100*Rect.phaseK g.c)*(‖v‖^2+h^2*‖v‖^4+ε) := by
  let μ := Move.run (s.first++s.rest) p
  let X := Rect.stepShape g.z p
  let V := Rect.stepPrice g.z h p
  have h₂ : ‖d‖^2 ≤ ‖v‖^2 := by
    have h₁ := norm_square_bound d
    rw [Fin.sum_univ_three] at h₁
    unfold dot at half
    linarith only [h₁,half,sq_nonneg ‖v‖]
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  have point (z : Position) : V z^2 ≤
      2*(V z+4*dot (Rect.arm g.z*d) (X z))^2 + 16*‖v‖^2*dot (X z) (X z) := by
    have pos : 0 ≤ dot (X z) (X z) := by simp only [dot,← sq]; positivity
    have hc := (cauchy (Rect.arm g.z*d) (X z)).trans
      (mul_le_mul_of_nonneg_right ((contraction g d).trans half) pos)
    linarith only [hc,sq_nonneg (V z + 8*dot (Rect.arm g.z*d) (X z))]
  apply (μ.mono point).trans
  rw [Law.expect_add,Law.expect_mul,Law.expect_mul]
  have hK := zero_le_one.trans (Rect.phaseK_ge g)
  have cost := (s.estimates hd hs he hh p).square
  have ht := mul_le_mul_of_nonneg_left (trace s hd hs he hh p) (sq_nonneg ‖v‖)
  unfold μ V X
  linarith only [cost,ht,mul_le_mul_of_nonneg_left h₂ hK,mul_le_mul_of_nonneg_left h₃
    (mul_nonneg hK (sq_nonneg h)),mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK
      (sq_nonneg (h*‖v‖))),mul_nonneg hK s.more.nonneg,mul_le_mul_of_nonneg_left s.error_le hK,
    mul_nonneg (zero_le_one.trans hh) (sq_nonneg ‖v‖),mul_nonneg hK (sq_nonneg ‖v‖),
    mul_nonneg hK (sq_nonneg (h*‖v‖^2))]

end Variance
end BorderRank.Exceptional.Line
