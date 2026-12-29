import BorderRank.HeatGameStep
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {v g e r k f j D m y u t q : ℝ}

def toll (v t u y : ℝ) := v+1/t*u^2+t*y^2

theorem young (u y : ℝ) (ht : 0 < t) : 2*|u*y| ≤ 1/t*u^2+t*y^2 := by
  rw [abs_mul]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc t (1/t),mul_one_div_cancel ht.ne']
  nlinarith only [sq_nonneg (|u|-t*|y|),sq_abs u,congrArg (fun a => t^2*a) (sq_abs y)]

theorem priceTaylor (ht : 1 ≤ t) (hv : 0 ≤ v) (ha : |u| ≤ 1/10) (hb : |y| ≤ 1/10)
    (hd : |u|^3 ≤ v) :
    exp (-(u+2*y)) ≤ 1-u+u^2/2-2*y + 100*toll v t u y := by
  have l := abs_le.mp ha
  have p := abs_le.mp hb
  have c := exp3 (x := -(u+2*y)) (by rw [abs_le];constructor <;> linarith)
  have z : |-(u+2*y)|^3 ≤ 8*(|u|^3+8*|y|^3) := by
    rw [abs_neg]
    have h := abs_add_le u (2*y)
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
    refine (pow_le_pow_left₀ (abs_nonneg _) h 3).trans ?_
    rcases le_total |u| (2*|y|) with a|a
    · have k := pow_le_pow_left₀ (add_nonneg (abs_nonneg u) (by positivity))
        (show |u|+2*|y| ≤ 4*|y| by linarith) 3
      linarith [show 0 ≤ |u|^3 by positivity]
    have k := pow_le_pow_left₀ (add_nonneg (abs_nonneg u) (by positivity))
      (show |u|+2*|y| ≤ 2*|u| by linarith) 3
    linarith [show 0 ≤ |y|^3 by positivity]
  have yy : |y|^3 ≤ y^2 := by
    rw [pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have pt : 0 < t := by linarith
  unfold toll
  linarith only [yy,hd,z,(abs_le.mp c).2,young u y pt,le_abs_self (u*y),
    hv,mul_le_mul_of_nonneg_right ht (sq_nonneg y),sq_nonneg y,
    show 0 ≤ 1/t*u^2 by positivity]

theorem Scale.B.smallprod {x y : ℝ} (hv : s.O (-6290) v)
    (a : s.B v 1900 x) (b : s.B v 4160 y) : |x*y| ≤ v := by
  have e : s.B v 0 (x*y) := (a.right (b.erase hv)).up
  simpa using e.le

/-- A pointwise minorant for one step of the clipped score.
The final square term is paid for by the compensated price variance. -/
theorem quotient (ht : t = s.p 320) (hv : s.O (-6290) v)
    (hu : s.B v 4000 u) (hm : s.B v 4150 m)
    (hg : s.B v 1850 (g-1+u)) (hD : s.B v 1850 (D-m))
    (hq : 0 ≤ q) (hb : q ≤ 2) (hl : -1 ≤ f)
    (hz : 0 ≤ r)
    (h : 1 - ((e + q * exp (-(u+2*y)))/g) ≤ r)
    (eq : D = f*(g-1)-(e-j)+q*(u-u^2/2)) (fj : f=j+q) :
    1-f + (D + (2*q)*y + u*m) - 10000*toll v t u y ≤ r := by
  have vp := hu.nonneg
  have tp : 1 ≤ t := by rw [ht,← s.zero];exact s.mono (by decide)
  have pt : 0 < t := by linarith
  have gd := hg.erase hv
  have a := (hu.erase hv).short
  have l := (hm.erase hv).short
  have b := gd.short
  have b₁ := (hD.erase hv).short
  have g₁ : 1/2 ≤ g := by linarith [abs_le.mp a,abs_le.mp b]
  have pg : 0 < g := by linarith
  have gp : s.B v 4160 (g-1) := ((hg.diff hu).up).eq (by ring)
  have tn : 0 ≤ 1/t*u^2 := by positivity
  have yn : 0 ≤ t*y^2 := by positivity
  have jn : |u*m| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul a l (abs_nonneg _) (by positivity)).trans (by norm_num)
  by_cases sy : |y| ≤ 1/10
  · have u₃ : |u|^3 ≤ v := by
      have u' := hu.erase hv
      have c : s.B v 0 (|u|^3) := (hu.abs3 u').up
      exact (le_abs_self _).trans (by simpa using c.le)
    have yt := priceTaylor tp vp (by linarith) sy u₃
    have inj := mul_le_mul_of_nonneg_left yt hq
    have z₁ := B.smallprod hv (hg.up (j:=1900)) (b:=((hD.sum hm).up (j:=4160)).eq
        (by ring : D=D-m+m))
    have z₂ := B.smallprod hv (hD.up (j:=1900)) (hu.up (j:=4160))
    have z₃ := B.smallprod hv ((hu.right (hm.erase hv)).up (j:=1900)) gp
    have z₄ : |(g-1+u)*y| * 2 ≤ v+t*y^2 := by
      have c := B.smallprod hv (hg.up (j:=1900)) (hg.up (j:=4160))
      have d := young (g-1+u) y pt
      rw [← pow_two,abs_of_nonneg (sq_nonneg _)] at c
      have p := one_div_le_one_div_of_le one_pos tp
      rw [div_one] at p
      linarith [mul_le_mul_of_nonneg_right p (sq_nonneg (g-1+u))]
    have z₅ : (g-1)*y ≤ toll v t u y := by
      unfold toll
      linarith only [young u y pt,z₄,neg_le_abs (u*y),le_abs_self ((g-1+u)*y),vp,tn,yn]
    have t₁ : 0 ≤ toll v t u y := by unfold toll;positivity
    have t₂ : v ≤ toll v t u y := by unfold toll;linarith
    apply le_trans _ h
    rw [le_sub_comm,div_le_iff₀ pg]
    linarith only [inj, mul_le_mul_of_nonneg_right hb t₁,
      mul_le_mul_of_nonneg_right g₁ t₁, mul_le_mul_of_nonneg_left z₅ hq,
      abs_le.mp z₁,abs_le.mp z₂,abs_le.mp z₃,t₂,t₁,eq,fj]
  have p : 1/10 ≤ |y| := (not_le.mp sy).le
  have ub : 2*q*y ≤ 4*|y| := by
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self y) hq,
      mul_le_mul_of_nonneg_right hb (abs_nonneg y)]
  unfold toll
  linarith only [abs_le.mp l,abs_le.mp b₁,abs_le.mp jn,ub,hz,hl,vp,tn,
    mul_le_mul_of_nonneg_right tp (sq_nonneg y),p,sq_abs y,
    mul_le_mul_of_nonneg_right p (abs_nonneg y)]
end BorderRank.Tripod.Capped.Heat
