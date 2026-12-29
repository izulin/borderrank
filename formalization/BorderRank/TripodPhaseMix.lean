import BorderRank.TripodPhasePrice

/-! Combining the moments across the compensating split. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Steering GoodPath
open Walk (Size)
set_option maxHeartbeats 1500000

theorem Block.mean_at {as : List Move} {h ε : ℝ} {d : Triple}
    (ha : Block as d h ε) (hd : total d = 0) (x : Position) (i : Fin 3) :
    |(Move.run as x).expect (fun y => stepShape x y i) - 2*h*d i| ≤
      13000*(‖d‖+h*‖d‖^2+ε) :=
  (coord_le _ i).trans (ha.mean hd x)

namespace Schedule
variable {r : ℕ} {a b : Size} {d : Triple} {h ε : ℝ} (s : Schedule (r:=r) a b d h ε)

theorem mean (hd : total d = 0) (x : Position) (i : Fin 3) :
    |(Move.run (s.first++s.rest) x).expect (fun y => stepShape x y i) - 2*h*d i| ≤
      phaseK*(‖d‖+h*‖d‖^2+ε) := by
  let μ := Move.run s.first x
  let g := fun y => (Move.run s.rest y).expect (fun z => stepShape y z i)
  have h₁ : |μ.expect (fun y => stepShape x y i) - 2*log 2*s.initial i| ≤
      13000*(‖s.initial‖+log 2*‖s.initial‖^2+1/r) :=
    s.one.mean_at (s.initial_total hd) x i
  have h₂ : |μ.expect g - 2*s.t*d i| ≤ 13000*(‖d‖+s.t*‖d‖^2+s.δ) := by
    simpa using average_error μ g (fun _ => 2*s.t*d i) (fun y => s.more.mean_at hd y i)
  have h₃ : |2*log 2*s.initial i - 2*log 2*d i| ≤ 4*‖d‖ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*log 2 by linarith [half_lower])]
    apply (mul_le_mul (by linarith [half_upper] : 2*log 2 ≤ 2)
      ((abs_sub _ _).trans (add_le_add ((coord_le _ i).trans s.initial_le) (coord_le d i)))
      (abs_nonneg _) (by norm_num)).trans
    linarith
  have he : (Move.run (s.first++s.rest) x).expect (fun y => stepShape x y i) =
      μ.expect (fun y => stepShape x y i) + μ.expect g := by
    rw [Move.run_append,← Law.expect_add]
    congr 1
    funext y
    rw [show (fun z => stepShape x z i) = fun z => stepShape x y i + stepShape y z i by
      funext z; exact congrFun (shape_split x y z) i,Law.expect_add,Law.expect_const]
  rw [he,phaseK,abs_le]
  have he' (u : ℝ) : h*u = log 2*u + s.t*u := by linear_combination u*s.elapsed
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,s.error,
    he' (d i),he' (‖d‖^2),s.initial_le,s.more.nonneg,s.one.nonneg,
    norm_nonneg d,mul_nonneg s.one.time_nonneg (sq_nonneg ‖d‖),
    mul_nonneg s.more.time_nonneg (sq_nonneg ‖d‖),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) s.initial_le 2) s.one.time_nonneg]

theorem square (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h) (x : Position) :
    (Move.run (s.first++s.rest) x).expect (fun y => compensated h d x y ^ 2) ≤
      phaseK*(‖d‖^2+h^2*‖d‖^4+ε) := by
  let B := 10^17*(‖d‖^2+h^2*‖d‖^4+s.δ)
  let μ := Move.run s.first x
  have h₁ : μ.expect (fun y => compensated (log 2) s.initial x y ^ 2) ≤
      10^17*(‖s.initial‖^2+h^2*‖s.initial‖^4+1/r) :=
    s.one.square (s.initial_total hd) (s.one_error.trans he) (s.initial_le.trans hs) hh
      (half_upper.trans hh) x
  have h₂ (y : Position) : (Move.run s.rest y).expect (fun z => compensated s.t d y z^2) ≤ B :=
    s.more.square hd (s.error_le.trans he) hs hh s.time_le y
  have h₃ (y : Position) (hy : ‖stepShape x y‖ ≤ 26) :
      (Move.run s.rest y).expect (fun z => compensated h d x z^2) ≤
      3*((compensated (log 2) s.initial x y)^2 + (234*‖d‖)^2 + B) := by
    have hd' : ‖d-s.initial‖ ≤ 2*‖d‖ := (norm_sub_le _ _).trans (by linarith [s.initial_le])
    have hd'' : |3/2*dot (d-s.initial) (stepShape x y)| ≤ 234*‖d‖ := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
      have h₄ := (dot_le (d-s.initial) (stepShape x y)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 3)) hy
          (norm_nonneg _) (by positivity))
      linarith
    have hd''' := pow_le_pow_left₀ (abs_nonneg _) hd'' 2
    rw [sq_abs] at hd'''
    have eq (z : Position) : compensated h d x z =
        compensated (log 2) s.initial x y + 3/2*dot (d-s.initial) (stepShape x y) +
        compensated s.t d y z := by
      rw [compensated,price_split s.elapsed x y z,shape_split x y z,dot_add]
      simp only [compensated,dot,Pi.sub_apply]
      ring
    apply ((Move.run s.rest y).mono (g := fun z =>
      3*(compensated (log 2) s.initial x y ^ 2+(234*‖d‖)^2+compensated s.t d y z^2))
      (fun z => by rw [eq]; apply (sq3 _ _ _).trans; linarith only [hd'''])).trans
    rw [Law.expect_mul,Law.expect_add,Law.expect_const]
    linarith only [h₂ y]
  rw [Move.run_append]
  apply (Law.mono_on (s.one_path x) h₃).trans
  rw [Law.expect_mul,Law.expect_add,Law.expect_add,Law.expect_const,Law.expect_const,phaseK]
  unfold μ at h₁
  unfold B
  linarith only [h₁,s.error,s.one.nonneg,s.more.nonneg,pow_le_pow_left₀ (norm_nonneg _) s.initial_le 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) s.initial_le 4) (sq_nonneg h),
    sq_nonneg ‖d‖,sq_nonneg (h*‖d‖^2)]

end Schedule
end BorderRank.Tripod.Capped
