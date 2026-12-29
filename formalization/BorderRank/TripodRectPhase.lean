import BorderRank.TripodRectMix

/-! Complete phase estimates, uniform for every direction with a given minimum mass. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1500000
open Walk (Size)

namespace Schedule
variable {g : Direction} {r : ℕ} {a b : Size} {d : Triple} {h ε : ℝ} (s : Schedule g (r:=r) a b d h ε)

theorem cross (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h) (x : Position)
    (i j : Fin 3) :
    |(Move.run (s.first++s.rest) x).expect (fun y => stepShape g.z x y i * stepShape g.z x y j) -
      ((if i=j then 2*g.z i else 0)-2*g.z i*g.z j)*h| ≤ phaseK g.c*covError h ‖d‖ ε := by
  let C : ℝ := (if i=j then 2*g.z i else 0)-2*g.z i*g.z j
  have hc : |C| ≤ 1 := by
    have hg : g.z i*g.z j ≤ 1/2*(1/2) :=
      mul_le_mul (g.upper i) (g.upper j) (g.positive j).le (by norm_num)
    have h₀ := mul_nonneg (g.positive i).le (g.positive j).le
    unfold C
    split <;> rw [abs_le] <;> constructor <;> linarith [g.positive i,g.upper i]
  have rp := R_pos g
  have hn := s.more.nonneg.trans s.error_le
  have hz := s.error_le.trans he
  let E := covError h ‖d‖ ε
  have hr : 1 + h*‖d‖ ≤ E := covError_one hh (norm_nonneg _) hn
  have hp : 1 ≤ E := by linarith [show 0 ≤ h*‖d‖ from mul_nonneg (by linarith) (norm_nonneg _)]
  have hf (y : Position) (k : Fin 3) :
      |(Move.run s.rest y).expect (fun z => stepShape g.z y z k)| ≤ 30000*R g*E := by
    have hl := s.more.mean_at hd y k
    have hm : |2*s.t*d k| ≤ 2*h*‖d‖ := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*s.t by linarith [s.more.time_nonneg])]
      exact mul_le_mul (by linarith [s.time_le]) (coord_le d k) (abs_nonneg _) (by linarith)
    have hq := mul_le_mul s.time_le (pow_le_of_le_one (norm_nonneg d) hs
      (show 2 ≠ 0 by decide)) (sq_nonneg _) (by linarith)
    rw [abs_le]
    have scale := fun {a b : ℝ} (e : a ≤ b) => mul_le_mul_of_nonneg_left e rp.le
    constructor <;> linarith only [abs_le.mp hl,abs_le.mp hm,scale hq,scale hr,scale hp,
      scale hs,scale hz,le_mul_of_one_le_left (show 0 ≤ h*‖d‖ by positivity) (R_ge g)]
  have one (y : Position) (hy : ‖stepShape g.z x y‖ ≤ 26*R g) :
      |(Move.run s.rest y).expect (fun z => stepShape g.z x z i * stepShape g.z x z j) - C*h| ≤
        phaseK g.c*E := by
    have hy' (k : Fin 3) := (coord_le _ k).trans hy
    have h₁ : |stepShape g.z x y i*stepShape g.z x y j| ≤ 26*R g*(26*R g) := by
      rw [abs_mul]
      exact mul_le_mul (hy' i) (hy' j) (abs_nonneg _) (by positivity)
    have h₂ (k l : Fin 3) :
        |stepShape g.z x y k * (Move.run s.rest y).expect (fun z => stepShape g.z y z l)| ≤
          26*R g*(30000*R g*E) := by
      rw [abs_mul]
      exact mul_le_mul (hy' k) (hf y l) (abs_nonneg _) (by positivity)
    have h₃ : |(Move.run s.rest y).expect (fun z => stepShape g.z y z i * stepShape g.z y z j) -
        C*s.t| ≤ R g^2*10^17*E := by
      apply (s.more.cross hd hz hs hh s.time_le y i j).trans
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left s.error_le (sq_nonneg _))) (by positivity)
    have h₄ : |C*h - C*s.t| ≤ 1 := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.time_le)]
      exact (mul_le_mul hc (show h-s.t ≤ 1 by linarith [s.elapsed,half_upper])
        (sub_nonneg.mpr s.time_le) zero_le_one).trans (by norm_num)
    have eq : (fun z => stepShape g.z x z i * stepShape g.z x z j) =
        fun z => stepShape g.z x y i*stepShape g.z x y j +
          stepShape g.z x y i*stepShape g.z y z j + stepShape g.z x y j*stepShape g.z y z i +
          stepShape g.z y z i*stepShape g.z y z j := by
      funext z
      rw [shape_split g.z x y z,Pi.add_apply,Pi.add_apply]
      ring
    rw [eq,Law.expect_add,Law.expect_add,Law.expect_add,Law.expect_const,
      Law.expect_mul,Law.expect_mul]
    change _ ≤ 10^23*R g^2*E
    rw [abs_le]
    constructor <;> linarith only [R2_ge g,mul_le_mul_of_nonneg_left hp (sq_nonneg (R g)),abs_le.mp h₁,abs_le.mp (h₂ i j),abs_le.mp (h₂ j i),
      abs_le.mp h₃,abs_le.mp h₄]
  rw [Move.run_append]
  have he' := bound_on (s.one_path x) (f := fun y =>
    (Move.run s.rest y).expect (fun z => stepShape g.z x z i*stepShape g.z x z j)-C*h) one
  rw [Law.expect_sub,Law.expect_const] at he'
  exact he'

theorem estimates (hd : total d = 0) (hs : ‖d‖ ≤ 1) (he : ε ≤ 1) (hh : 1 ≤ h)
    (x : Position) : Estimates g.z (phaseK g.c) h ε d x (Move.run (s.first++s.rest) x) := by
  have h₁ : 0 ≤ ε := s.more.nonneg.trans s.error_le
  have h₂ : 10^6 * R g ≤ phaseK g.c := by
    change _ ≤ 10^23*R g^2
    linarith only [R_sq g,sq_nonneg (R g)]
  have h₃ : 10^6 ≤ phaseK g.c := by linarith [R_ge g]
  refine ⟨?_,fun i => (s.mean hd x i).trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),
    s.cross hd hs he hh x,(s.cost hd hs x).trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
    s.square hd hs he hh x⟩
  have ht : Move.duration (s.first++s.rest) = h := by
    rw [Move.duration_append,s.one.time,s.more.time]
    exact s.elapsed.symm
  apply all_imp (step_bounds g ht le_rfl hh x)
  intro y hy
  constructor
  · exact hy.1.trans (mul_le_mul_of_nonneg_right (by linarith [R_ge g]) (by linarith))
  · exact hy.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end Schedule

/-- Integer implementation of a phase of n halvings of r slots each.
The terminal sizes are fixed before the bias is chosen. -/
theorem phase (g : Direction) {n r p : ℕ} {d : Triple} {a b : Size}
    (hn : 2 ≤ n) (hr : 112 ≤ (r:ℝ)*g.c) (hr' : n ≤ r) (hp : 0 < p)
    (hd : total d = 0) (hsmall : ‖d‖ ≤ g.c)
    (fit : Fits p (2^(n-1)*p) (2^n*(r*p)) (r*p) g.z a b) :
    ∃ as, Ready a b as ∧ ∀ x, Estimates g.z (phaseK g.c) (n*log 2) ((n:ℝ)/r) d x (Move.run as x) := by
  obtain ⟨s⟩ := schedule hn hr hp hd hsmall fit
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr'' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h₁ : (n:ℝ)/r ≤ 1 := (div_le_one hr'').mpr (by exact_mod_cast hr')
  have h₂ : 1 ≤ (n:ℝ)*log 2 := by
    linarith only [mul_le_mul hn' half_lower (by norm_num) (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨_,s.ready,s.estimates hd (hsmall.trans g.c_le) h₁ h₂⟩

end BorderRank.Tripod.Capped.Rect
