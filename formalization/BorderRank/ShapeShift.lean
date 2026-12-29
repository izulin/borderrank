import BorderRank.ShapeSplit

/-! Raising the short target by B√s changes the log price by a constant. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {x y z W s C A B : ℝ}

def loss (A B : ℝ) := 12*A^2*(2*B+B^2)

structure Region (A x y z : ℝ) : Prop where
  bound : 1 ≤ A
  pos : 0 < z
  zx : z ≤ x
  zy : z ≤ y
  xy : x ≤ A*y
  yx : y ≤ A*x
  edge : x*y ≤ z*(x+y)

namespace Region
variable (r : Region A x y z)
include r

theorem px : 0 < x := r.pos.trans_le r.zx
theorem py : 0 < y := r.pos.trans_le r.zy

theorem flat : x+y ≤ curve x y z := by
  have e := gap_lo r.px r.py r.pos
  linarith [(nonneg_of_mul_nonneg_left ((sq_nonneg _).trans e) r.pos)]

theorem pw : 0 < curve x y z := (add_pos r.px r.py).trans_le r.flat

theorem near : q x y ≤ z := (div_le_iff₀ (add_pos r.px r.py)).mpr r.edge

theorem bounds :
    x ≤ 2*A*z ∧ y ≤ 2*A*z ∧ curve x y z ≤ 12*A*z := by
  have u := r.bound
  have hx := r.px
  have hy := r.py
  have hz := r.pos
  have e : x ≤ 2*A*z := by
    apply (mul_le_mul_iff_left₀ hy).mp
    linarith only [r.edge,mul_le_mul_of_nonneg_left r.xy hz.le,
      mul_le_mul_of_nonneg_left u (mul_nonneg hz.le hy.le)]
  have f : y ≤ 2*A*z := by
    apply (mul_le_mul_iff_left₀ hx).mp
    linarith only [r.edge,mul_le_mul_of_nonneg_left r.yx hz.le,
      mul_le_mul_of_nonneg_left u (mul_nonneg hz.le hx.le)]
  exact ⟨e,f,by linarith [gap_hi hx hy hz r.zx r.zy r.edge]⟩

theorem margin : curve x y z ≤ (12*A)^2*(x-q x y) ∧
    curve x y z ≤ (12*A)^2*(y-q x y) := by
  have hx := r.px
  have hy := r.py
  have ha := zero_lt_one.trans_le r.bound
  have l := mul_le_mul_of_nonneg_left r.zx (by positivity : 0 ≤ 12*A)
  have m := mul_le_mul_of_nonneg_left r.zy (by positivity : 0 ≤ 12*A)
  have b := mul_le_mul_of_nonneg_left r.flat r.pw.le
  have e := r.bounds.2.2
  unfold q
  constructor
  · field_simp
    linarith only [b,pow_le_pow_left₀ r.pw.le (e.trans l) 2]
  · field_simp
    linarith only [b,pow_le_pow_left₀ r.pw.le (e.trans m) 2]

theorem short (hs : 0 < s) (h : s*(curve x y z-x-y) ≤ curve x y z) :
    (z-q x y)*√s ≤ curve x y z := by
  have hz := r.pos
  have p := r.pw
  have a : z ≤ curve x y z := by linarith [r.zx,r.py,r.flat]
  have e := mul_le_mul_of_nonneg_right (gap_lo r.px r.py hz) hs.le
  have e' : ((z-q x y)*√s)^2 ≤ (curve x y z)^2 := by
    rw [mul_pow,sq_sqrt hs.le]
    linarith only [e,mul_le_mul_of_nonneg_right h hz.le,mul_le_mul_of_nonneg_right a p.le]
  exact le_of_sq_le_sq e' p.le

theorem lifted (hs : 0 < s) (h : s*(curve x y z-x-y) ≤ curve x y z)
    (sw : 4*s ≤ curve x y z) (hb : 0 ≤ B) (big : (12*A)^2*(1+B) ≤ √s) :
    Region A x y (z+B*√s) := by
  have t := r.short hs h
  have hpos := r.pos
  have p := r.pw
  have e : (z+B*√s-q x y)*√s ≤ (1+B)*curve x y z := by
    linarith only [t,mul_le_mul_of_nonneg_left (by linarith : s ≤ curve x y z) hb,
      congrArg (fun a : ℝ => B*a) (sq_sqrt hs.le)]
  have b : (12*A)^2*(z+B*√s-q x y) ≤ curve x y z := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hs)).mp
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (12*A)),mul_le_mul_of_nonneg_right big p.le]
  have ha := zero_lt_one.trans_le r.bound
  refine ⟨r.bound,by positivity,?_,?_,r.xy,r.yx,?_⟩
  · linarith [(mul_le_mul_iff_right₀ (by positivity : 0 < (12*A)^2)).mp (b.trans r.margin.1)]
  · linarith [(mul_le_mul_iff_right₀ (by positivity : 0 < (12*A)^2)).mp (b.trans r.margin.2)]
  exact r.edge.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (add_pos r.px r.py).le)

theorem change (hs : 0 < s) (h : s*(curve x y z-x-y) ≤ curve x y z)
    (sw : 4*s ≤ curve x y z) (hb : 0 ≤ B) :
    curve x y (z+B*√s) ≤ curve x y z + loss A B := by
  have hx := r.px
  have hy := r.py
  have hz := r.pos
  have ha := zero_lt_one.trans_le r.bound
  have e : (z+B*√s-q x y)^2 ≤ (z-q x y)^2+(2*B+B^2)*curve x y z := by
    linarith only [mul_le_mul_of_nonneg_left (r.short hs h) hb,
      mul_le_mul_of_nonneg_left (by linarith : s ≤ curve x y z) (sq_nonneg B),
      congrArg (fun a : ℝ => B^2*a) (sq_sqrt hs.le)]
  have b : (x+y)^2 ≤ 4*A*(x*y) := by
    linarith only [mul_le_mul_of_nonneg_right r.xy hx.le,mul_le_mul_of_nonneg_right r.yx hy.le,
      mul_le_mul_of_nonneg_right r.bound (mul_pos hx hy).le]
  have p := identity hx hy (by positivity : 0 < z+B*√s)
  have u := identity hx hy hz
  have l : (z+B*√s-q x y)^2/(4*(z+B*√s))*((x+y)^2/(x*y)) ≤
      ((z-q x y)^2+(2*B+B^2)*curve x y z)/(4*z)*((x+y)^2/(x*y)) := by
    refine mul_le_mul_of_nonneg_right (div_le_div₀ ((sq_nonneg _).trans e) e (by positivity) ?_) (by positivity)
    linarith [show 0 ≤ B*√s by positivity]
  have d : (2*B+B^2)*curve x y z/(4*z)*((x+y)^2/(x*y)) ≤ loss A B := by
    have e₁ : (2*B+B^2)*curve x y z/(4*z) ≤ (2*B+B^2)*(3*A) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left r.bounds.2.2 (by positivity : 0 ≤ 2*B+B^2)]
    have e₂ := (div_le_iff₀ (mul_pos hx hy)).mpr b
    exact (mul_le_mul e₁ e₂ (by positivity) (by positivity)).trans_eq (by unfold loss;ring)
  rw [add_div,add_mul] at l
  linarith only [p,u,l,d]

end Region
end BorderRank.Steering.Edge
