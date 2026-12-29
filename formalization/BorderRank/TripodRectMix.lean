import BorderRank.TripodRectPrice

/-! Rectangular first moment and second compensated price across the split. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1500000
open Walk (Size)

theorem Batch.mean_at {g : Direction} {as : List Move} {h ε : ℝ} {d : Triple}
    (ha : Batch g as d h ε) (hd : total d = 0) (x : Position) (i : Fin 3) :
    |(Move.run as x).expect (fun y => stepShape g.z x y i) - 2*h*d i| ≤
      13000*R g*(‖d‖+h*‖d‖^2+ε) :=
  (coord_le _ i).trans (ha.mean hd x)

namespace Schedule
variable {g : Direction} {r : ℕ} {a b : Size} {d : Triple} {h ε : ℝ} (s : Schedule g (r:=r) a b d h ε)

theorem mean (hd : total d = 0) (x : Position) (i : Fin 3) :
    |(Move.run (s.first++s.rest) x).expect (fun y => stepShape g.z x y i) - 2*h*d i| ≤
      10^6*R g*(‖d‖+h*‖d‖^2+ε) := by
  let μ := Move.run s.first x
  let F := fun y => (Move.run s.rest y).expect (fun z => stepShape g.z y z i)
  have h₁ : |μ.expect (fun y => stepShape g.z x y i) - 2*log 2*s.initial i| ≤
      13000*R g*(‖s.initial‖+log 2*‖s.initial‖^2+1/r) :=
    s.one.mean_at (s.initial_total hd) x i
  have h₂ : |μ.expect F - 2*s.t*d i| ≤ 13000*R g*(‖d‖+s.t*‖d‖^2+s.δ) := by
    simpa using average_error μ F (fun _ => 2*s.t*d i) (fun y => s.more.mean_at hd y i)
  have h₃ : |2*log 2*s.initial i - 2*log 2*d i| ≤ 4*‖d‖ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*log 2 by linarith [half_lower])]
    apply (mul_le_mul (by linarith [half_upper] : 2*log 2 ≤ 2)
      ((abs_sub _ _).trans (add_le_add ((coord_le _ i).trans s.initial_le) (coord_le d i)))
      (abs_nonneg _) (by norm_num)).trans
    linarith
  have he : (Move.run (s.first++s.rest) x).expect (fun y => stepShape g.z x y i) =
      μ.expect (fun y => stepShape g.z x y i) + μ.expect F := by
    rw [Move.run_append,← Law.expect_add]
    congr 1
    funext y
    rw [show (fun z => stepShape g.z x z i) = fun z => stepShape g.z x y i + stepShape g.z y z i by
      funext z; exact congrFun (shape_split g.z x y z) i,Law.expect_add,Law.expect_const]
  rw [he,abs_le]
  have he' (u : ℝ) : h*u = log 2*u + s.t*u := by linear_combination u*s.elapsed
  have pos := (R_pos g).le
  have scale := fun {a b : ℝ} (e : a ≤ b) => mul_le_mul_of_nonneg_left e pos
  have eq := fun {a b : ℝ} (e : a = b) => congrArg (fun t => R g*t) e
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,eq s.error,
    he' (d i),eq (he' (‖d‖^2)),scale s.initial_le,scale s.more.nonneg,scale s.one.nonneg,
    le_mul_of_one_le_left (norm_nonneg d) (R_ge g),norm_nonneg d,
    scale (mul_nonneg s.one.time_nonneg (sq_nonneg ‖d‖)),
    scale (mul_nonneg s.more.time_nonneg (sq_nonneg ‖d‖)),
    scale (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) s.initial_le 2)
      s.one.time_nonneg)]

theorem square (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h) (x : Position) :
    (Move.run (s.first++s.rest) x).expect (fun y => compensated g.z h d x y ^ 2) ≤
      phaseK g.c*(‖d‖^2+h^2*‖d‖^4+ε) := by
  let B := R g^2*10^18*(‖d‖^2+h^2*‖d‖^4+s.δ)
  let μ := Move.run s.first x
  have h₁ : μ.expect (fun y => compensated g.z (log 2) s.initial x y ^ 2) ≤
      R g^2*10^18*(‖s.initial‖^2+h^2*‖s.initial‖^4+1/r) :=
    s.one.square (s.initial_total hd) (s.one_error.trans he) (s.initial_le.trans hs) hh
      (half_upper.trans hh) x
  have h₂ (y : Position) : (Move.run s.rest y).expect (fun z => compensated g.z s.t d y z^2) ≤ B :=
    s.more.square hd (s.error_le.trans he) hs hh s.time_le y
  have h₃ (y : Position) (hy : ‖stepShape g.z x y‖ ≤ 26*R g) :
      (Move.run s.rest y).expect (fun z => compensated g.z h d x z^2) ≤
      3*((compensated g.z (log 2) s.initial x y)^2 + (624*R g*‖d‖)^2 + B) := by
    have hd' : ‖d-s.initial‖ ≤ 2*‖d‖ := (norm_sub_le _ _).trans (by linarith [s.initial_le])
    have rpos := R_pos g
    have hd'' : |4*dot (arm g.z*(d-s.initial)) (stepShape g.z x y)| ≤ 624*R g*‖d‖ := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      have h₄ := (arm_dot g (d-s.initial) (stepShape g.z x y)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 3)) hy
          (norm_nonneg _) (by positivity))
      linarith
    have hd''' := pow_le_pow_left₀ (abs_nonneg _) hd'' 2
    rw [sq_abs] at hd'''
    have eq (z : Position) : compensated g.z h d x z =
        compensated g.z (log 2) s.initial x y + 4*dot (arm g.z*(d-s.initial)) (stepShape g.z x y) +
        compensated g.z s.t d y z := by
      rw [compensated,price_split g.z s.elapsed x y z,shape_split g.z x y z,dot_add]
      simp only [compensated,dot,Pi.sub_apply,Pi.mul_apply]
      ring
    apply ((Move.run s.rest y).mono (g := fun z =>
      3*(compensated g.z (log 2) s.initial x y ^ 2+(624*R g*‖d‖)^2+compensated g.z s.t d y z^2))
      (fun z => by rw [eq]; apply (sq3 _ _ _).trans; linarith only [hd'''])).trans
    rw [Law.expect_mul,Law.expect_add,Law.expect_const]
    linarith only [h₂ y]
  rw [Move.run_append]
  apply (Law.mono_on (s.one_path x) h₃).trans
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_const,phaseK]
  unfold μ at h₁
  unfold B
  change _ ≤ 10^23*R g^2*_
  have scale := fun {a b : ℝ} (e : a ≤ b) => mul_le_mul_of_nonneg_left e (sq_nonneg (R g))
  linarith only [h₁,congrArg (fun t => R g^2*t) s.error,scale s.one.nonneg,scale s.more.nonneg,
    scale (pow_le_pow_left₀ (norm_nonneg _) s.initial_le 2),
    scale (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) s.initial_le 4) (sq_nonneg h)),
    scale (sq_nonneg ‖d‖),scale (sq_nonneg (h*‖d‖^2))]

end Schedule
end BorderRank.Tripod.Capped.Rect
