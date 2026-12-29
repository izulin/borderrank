import BorderRank.TripodMoving
import BorderRank.TripodMovingPlan

/-! Appendix J.1, lower bound through and above the transition.
All constants are uniform in the coefficient field. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Moving
open Real
universe u
variable {K : Type u} [Field K] {x y z w M : ℝ} {U V N : ℕ}

def cutoff (M : ℝ) := 1+((M+1)/gap)^2

theorem scale (pm : 1 ≤ M) (py : 0 < y) (mx : x ≤ M*y) (ew : w=x+y)
    (large : cutoff M ≤ w) :
    1 ≤ w ∧ √w ≤ y ∧ 1 ≤ gap*y/√w := by
  have hw : 1 ≤ w := by unfold cutoff at large; linarith [sq_nonneg ((M+1)/gap)]
  have pg := gap_pos
  have pw : 0 < w := by linarith
  have sw : (M+1)/gap ≤ √w :=
    le_sqrt_of_sq_le (by unfold cutoff at large; linarith)
  have m : 0 < M+1 := by linarith
  have s : 0 < √w := sqrt_pos.mpr pw
  have u : √w ≤ gap*y := by
    apply le_of_mul_le_mul_left _ m
    have a := mul_le_mul_of_nonneg_right ((div_le_iff₀ pg).mp sw) s.le
    have b := mul_le_mul_of_nonneg_left (show w ≤ (M+1)*y by linarith) pg.le
    linarith only [a,b,congrArg (fun r => r*gap) (sq_sqrt pw.le)]
  exact ⟨hw,u.trans (mul_le_of_le_one_left py.le (by norm_num [gap])),(one_le_div s).mpr u⟩

theorem crop {c d : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d) (hn : 0 < N)
    (hz : c-d ≤ log N) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ c-d ≤ log n ∧ log n ≤ c := by
  by_cases e : log N ≤ c
  · exact ⟨N,hn,le_rfl,hz,e⟩
  have a := Nat.floor_le (exp_pos c).le
  have b : 1 ≤ ⌊exp c⌋₊ := Nat.le_floor (by simpa using (one_le_exp_iff.mpr hc))
  have p : 0 < (⌊exp c⌋₊:ℝ) := by exact_mod_cast b
  refine ⟨⌊exp c⌋₊,b,?_,?_,?_⟩
  · exact Nat.cast_le.mp (a.trans ((lt_log_iff_exp_lt (by positivity)).mp (lt_of_not_ge e)).le)
  · have t : 1 ≤ (⌊exp c⌋₊:ℝ) := by exact_mod_cast b
    have v : exp c ≤ (⌊exp c⌋₊:ℝ)*2 := by linarith [Nat.lt_floor_add_one (exp c)]
    have l := log_le_log (exp_pos c) v
    rw [log_exp,log_mul p.ne' (by positivity)] at l
    linarith [log_two.2]
  exact (log_le_iff_le_exp p).mpr a

theorem window (G : Geometry K) (ctl : ∀ h, Control (G.point h))
    (hu : 0 < U) (hv : 0 < V) (hn : 0 < N)
    (ex : x = log U) (ey : y = log V) (ew : w = x+y)
    (hw : 1 ≤ w) (hy : √w ≤ y) (hx : y ≤ x)
    (hz : x*y/w-gap*y/√w ≤ log N) (hd : 1 ≤ gap*y/√w) :
    exp (w+gap/4) ≤ (br (mm K U V N):ℝ) := by
  have px : 0 ≤ x := (sqrt_nonneg _).trans (hy.trans hx)
  have py : 0 ≤ y := (sqrt_nonneg _).trans hy
  have pw : 0 < w := by linarith
  obtain ⟨n,pn,le,lo,hi⟩ := crop (by positivity) hd hn hz
  let R := br (mm K U V n)
  have r : U*V ≤ R := by
    simpa only [one_mul,br_one] using flatten_ab K 1 U V n pn
  have pr : 0 < R := (Nat.mul_pos hu hv).trans_le r
  have a : w ≤ log R := by
    rw [ew,ex,ey,← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast r)
  obtain ⟨h,⟨p⟩⟩ := plan_exists G hu hv pn pr ex ey rfl ew hw hy hx lo hi a
  have b := conclude _ (ctl h) ((G.point h).mm_pos hu hv pn) (realizes _) p
  exact ((le_log_iff_exp_le (by positivity)).mp b).trans
    (Nat.cast_le.mpr ((mm_crop K le_rfl le_rfl le).mono))

/-- A gap for the rank of the unbatched product. The only dependence
on the longest-to-middle log aspect ratio is in the cutoff. -/
theorem threshold_lower :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ M : ℝ, 1 ≤ M → ∃ W : ℝ,
      ∀ {K : Type u} [Field K] [Infinite K] (G : Geometry K),
        (∀ h, Control (G.point h)) → ∀ U V N : ℕ, 0 < N → N ≤ V → 1 < V → V ≤ U →
        let x := log U
        let y := log V
        let w := x+y
        x ≤ M*y → W ≤ w → x*y/w-ε*y/√w ≤ log N →
        (1+δ)*exp (BorderRank.logPrice U V N) ≤ (br (mm K U V N):ℝ) := by
  obtain ⟨l,pl,all⟩ := every_shape.{u}
  let a := exp (gap/8)
  let b := (1+l*(gap/8))^((1:ℝ)/11550)
  have pg := gap_pos
  have da : 1 < a := one_lt_exp_iff.mpr (by positivity)
  have db : 1 < b := Real.one_lt_rpow (lt_add_of_pos_right _ (by positivity)) (by norm_num)
  refine ⟨gap,min a b-1,pg,sub_pos.mpr (lt_min da db),?_⟩
  intro M pm
  refine ⟨cutoff M,?_⟩
  intro K _ _ G ctl U V N hn nv vh vu x y w ratio large hz
  have hv : 0 < V := by omega
  have hu : 0 < U := by omega
  have py : 0 < y := log_pos (by exact_mod_cast vh)
  have xy : y ≤ x := log_le_log (by positivity) (by exact_mod_cast vu)
  obtain ⟨hw,hy,hd⟩ := scale pm py ratio (show w = x+y from rfl) large
  let P := BorderRank.logPrice U V N
  rw [show 1+(min a b-1) = min a b by ring]
  by_cases small : P ≤ w+gap/8
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le).trans ?_
    change exp (gap/8)*exp P ≤ _
    rw [← exp_add]
    exact (exp_le_exp.mpr (show gap/8+P ≤ w+gap/4 by linarith)).trans
      (window G ctl hu hv hn rfl rfl rfl hw hy xy hz hd)
  have q := all G U V N 1 hn (nv.trans vu) nv (by decide)
  simp only [Nat.cast_one,one_mul,br_one] at q
  have f : gap/8 ≤ factor (exp P) ((U:ℝ)*V) 1 := by
    rw [factor,log_div (exp_pos _).ne' (by positivity),log_exp,
      log_mul (by positivity) (by positivity),Nat.cast_one,log_one,add_zero,div_one]
    change gap/8 ≤ min (P-(x+y)) P
    apply le_min <;> dsimp only [w] at * <;> linarith
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) q
  exact Real.rpow_le_rpow (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left f pl.le))
    (by norm_num)

end BorderRank.Tripod.Moving
