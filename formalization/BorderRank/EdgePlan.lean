import BorderRank.EdgeTime

/-! Construct the shifted target and phase schedule. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {x y z W s C A B : ℝ}

def shape (x y z : ℝ) : Triple := fun i => if i=0 then z else if i=1 then x else y
def floorMass (A : ℝ) := 1/(9*(2*A))
def allowance (A C : ℝ) := 2*C*√(1+loss A (boost C))+1
def needed (A C : ℝ) := max ((12*A)^2*(1+boost C)) ((boost C+2*C+1)/(floorMass A)^2)

theorem Region.choose (r : Region A x y z) :
    ∃ g : Direction, g.c = floorMass A ∧ ∀ i, side g.z i * curve x y z = shape x y z i := by
  obtain ⟨g,h,e,f,l⟩ := rectangle_bounded r.pos r.zx r.zy r.edge
    (by linarith [r.bound] : 1 ≤ 2*A) r.bounds.1 r.bounds.2.1
  refine ⟨g,h,?_⟩
  intro i
  fin_cases i <;> norm_num [shape,e,f,l,div_mul_cancel₀ _ r.pw.ne']

theorem no_overshoot {X : Triple} {g : Direction} (hc : 0 ≤ C) (hw : 2*s ≤ W) (hs : 1 ≤ s)
    (h : ∀ i, side g.z i * W = X i + (if i=0 then B*√s else 0))
    (i : Fin 3) :
    X i ≤ side g.z i*s + side g.z i*Phase.paid (duration W s*log 2) s -
      (if i=0 then B*√s else 0) + allowance A C := by
  have a := (le_abs_self _).trans (g.side_le i)
  have b := mul_le_mul_of_nonneg_left (stopping hs hw).2.1
    ((sq_nonneg _).trans (show g.c^2 ≤ side g.z i by
      linarith only [direction_lo g i,sq_nonneg g.c]))
  unfold allowance
  linarith only [a,b,h i,show 0 ≤ 2*C*√(1+loss A (boost C)) by positivity]

theorem gap_remain (r : Region A x y z) (hs : 0 < s)
    (h : s*(curve x y z-x-y) ≤ curve x y z)
    (sw : 4*s ≤ curve x y z) (hb : 0 ≤ B) (w : curve x y z ≤ W)
    (g : Direction)
    (e : ∀ i, side g.z i * W = shape x y (z+B*√s) i) :
    side g.z 0*s - q (side g.z 1*s) (side g.z 2*s) ≤ (1+B/4)*√s := by
  have p := r.pw.trans_le w
  have t (i) : side g.z i*s = (s/W)*shape x y (z+B*√s) i := by
    rw [← e i];field_simp
  rw [t,t,t]
  simp only [shape,ite_true,show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide,ite_false,scale r.px r.py (div_pos hs p)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_le_iff₀ p]
  have a := mul_le_mul_of_nonneg_right ((r.short hs h).trans w) (sqrt_nonneg s)
  rw [mul_assoc,← sq,sq_sqrt hs.le] at a
  linarith only [a,mul_le_mul_of_nonneg_right (sw.trans w) (show 0 ≤ B*√s by positivity)]

theorem nondecrease (r : Region A x y z) (hb : 0 ≤ B) :
    curve x y z ≤ curve x y (z+B) := by
  have b := r.pos
  have p := r.near
  have e := identity r.px r.py r.pos
  have t := identity r.px r.py (show 0 < z+B by positivity)
  have u : (z-q x y)^2/(4*z) ≤ (z+B-q x y)^2/(4*(z+B)) := by
    field_simp
    linarith only [mul_nonneg hb (sq_nonneg z),mul_nonneg hb (sq_nonneg (q x y)),
      mul_nonneg (sq_nonneg B) b.le,
      mul_nonneg hb (sub_nonneg.mpr (pow_le_pow_left₀
        (show 0 ≤ q x y from div_nonneg (mul_pos r.px r.py).le (add_pos r.px r.py).le) p 2))]
  linarith only [t,e,mul_le_mul_of_nonneg_right u
    (div_nonneg (sq_nonneg (x+y)) (mul_pos r.px r.py).le)]

theorem plan (r : Region A x y z) {k : ℕ} (hk : 200 ≤ k)
    (hs : 1 ≤ time k) (hc : 0 ≤ C)
    (big : needed A C ≤ √(time k))
    (h : time k*(curve x y z-x-y) ≤ curve x y z)
    (sw : 4*time k ≤ curve x y z) :
    ∃ (g : Direction) (n : ℕ), g.c = floorMass A ∧ 2*Clock.R k ≤ n ∧
      (2:ℝ)^n ≤ 2*exp (curve x y z + loss A (boost C)) *
        √((curve x y z + loss A (boost C))/time k) ∧
      Frame.Shape.Split (shape x y z) g n k C (allowance A C) := by
  let s := time k
  let B := boost C
  let W := curve x y (z+B*√s)
  have ps : 0 < s := time_pos _
  have pb : 0 ≤ B := by unfold B boost; positivity
  have a := r.lifted ps h sw pb ((le_max_left _ _).trans big)
  have w : curve x y z ≤ W := nondecrease r (mul_nonneg pb (sqrt_nonneg _))
  have d : W ≤ curve x y z + loss A B := r.change ps h sw pb
  have p := r.pw.trans_le w
  have t : 2*s ≤ W := by linarith
  obtain ⟨g,eq,loc⟩ := a.choose
  refine ⟨g,duration W s,eq,?_,?_,?_⟩
  · have e := t.trans (stopping hs t).1
    unfold s time at e
    rw [← mul_assoc] at e
    exact_mod_cast (mul_le_mul_iff_left₀ (log_pos (by norm_num : (1:ℝ)<2))).mp e
  · apply (stopping hs t).2.2.trans
    gcongr
  have er : s*(1-2*g.z 0)^2 ≤ 1 + loss A B := by
    have l := long_sides g
    have j : side g.z 1*W = x := loc 1
    have m : side g.z 2*W = y := loc 2
    have v : W*(1-2*g.z 0)^2 = W-x-y := by
      rw [← l]
      linarith only [j,m]
    apply (mul_le_mul_iff_right₀ p).mp
    rw [mul_left_comm, v]
    have l0 : 0 ≤ loss A B := by unfold loss;positivity
    linarith only [h,w,mul_le_mul_of_nonneg_left d ps.le,
      mul_le_mul_of_nonneg_right (show s ≤ W by linarith) l0]
  refine split g _ hs hc (by unfold loss;positivity : 0 ≤ 1 + loss A B)
    (reserve_small hk) ?_ er (le_add_of_nonneg_right zero_le_one)
    (gap_remain r ps h sw pb w g loc) ?_
  · have b : (boost C + 2*C+1)/g.c^2 ≤ √s := by
      rw [eq];exact (le_max_right _ _).trans big
    have f := (div_le_iff₀ (pow_pos g.pos 2)).mp b
    have q := mul_le_mul_of_nonneg_right f (sqrt_nonneg s)
    rw [mul_right_comm (√s),← sq,sq_sqrt ps.le] at q
    exact q.trans_eq (mul_comm _ _)
  · apply no_overshoot hc t hs (B := B)
    intro i
    rw [loc i]
    unfold shape
    split <;> simp_all only [add_zero]

end BorderRank.Steering.Edge
