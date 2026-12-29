import BorderRank.TrackingMotion

/-! Effect of a typical run on price, width and imbalance. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape

theorem imb_sub (g : Direction) (x y : Triple) :
    imbalance g (x-y) = imbalance g x - imbalance g y := by
  simp only [imbalance,longRate,Pi.sub_apply]
  ring

theorem off_sub (g : Direction) (x y : Triple) :
    offset g (x-y) = offset g x - offset g y := by
  rw [offset,imb_sub]
  simp only [offset,longRate,Pi.sub_apply]
  ring

theorem imb_smul (g : Direction) (r : ℝ) (x : Triple) :
    imbalance g (r • x) = r*imbalance g x := by
  simp only [imbalance,longRate,Pi.smul_apply,smul_eq_mul]
  ring

theorem off_smul (g : Direction) (r : ℝ) (x : Triple) :
    offset g (r • x) = r*offset g x := by
  rw [offset,imb_smul]
  simp only [offset,longRate,Pi.smul_apply,smul_eq_mul]
  ring

theorem side_coord (g : Direction) :
    imbalance g (side g.z) = 0 ∧ offset g (side g.z) = 0 := by
  have hl : longRate g (side g.z) = 1 := div_self (add_pos (side_pos g 1) (side_pos g 2)).ne'
  simp [imbalance,offset,hl]

variable {n : ℕ} {x y : Position} {ρ ξ : ℝ} {g : Direction}

theorem Typical.tilted
    (h : Typical (g.z + ξ • tilt) n ρ x y)
    (hc : g.c = 1/12) (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hs : |ξ| ≤ 1/8) :
    let t := n*log 2
    |dot (prices g.z) y.gain - dot (prices g.z) x.gain - t| ≤
        432*ρ + prices g.z 0 * (4*t*ξ^2 + 28*|ξ| *ρ*√n) ∧
    |imbalance g y.gain - imbalance g x.gain - 2*t*ξ| ≤ 1000*ρ*√n ∧
    |offset g y.gain - offset g x.gain + 4*t*ξ^2| ≤ 1000*ρ*√n := by
  obtain ⟨m,hm,nm,delta⟩ := h
  let t := n*log 2
  let e := y.gain-x.gain - leading g.z (ξ • tilt) m t
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (by linarith [Clock.logtwo.1])
  have en : ‖e‖ ≤ ρ := delta
  have p : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  have l : ρ ≤ ρ*√n := le_mul_of_one_le_right hr p
  dsimp only
  constructor
  · have a := tilt_charge g hm ht ξ
    rw [hc] at a
    have w : |dot (prices g.z) e| ≤ 432*ρ := by
      have b := g.price_le
      norm_num [hc,pBound] at b
      exact (dot_le _ _).trans (by
        linarith only [mul_le_mul b en (norm_nonneg _) (by norm_num)])
    unfold e at w
    rw [dot_sub,dot_sub] at w
    rw [show dot (prices g.z) y.gain - dot (prices g.z) x.gain - n*log 2 =
      (dot (prices g.z) y.gain - dot (prices g.z) x.gain -
        dot (prices g.z) (leading g.z (ξ • tilt) m t)) +
        (dot (prices g.z) (leading g.z (ξ • tilt) m t) - t) by unfold t;ring]
    refine (abs_add_le _ _).trans (add_le_add w (a.trans ?_))
    apply mul_le_mul_of_nonneg_left _ (g.price_nonneg 0)
    unfold t
    linarith only [mul_le_mul_of_nonneg_left nm (abs_nonneg ξ)]
  let u := y.gain - x.gain - t • side g.z - (2*t*ξ) • axis g - (-4*t*ξ^2) • Move.unit 0
  have eu : u = e + (gain g.z m + ξ • gain tilt m) := by
    unfold u e
    rw [leading_tilt]
    abel
  have nu : ‖u‖ ≤ 6*ρ*√n := by
    rw [eu]
    refine (norm_add_le _ _).trans ((add_le_add en (norm_add_le _ _)).trans ?_)
    have a : ‖gain g.z m‖ ≤ 4*(ρ*√n) := (gain_le _ _).trans (by
      linarith only [mul_le_mul g.small nm (norm_nonneg _) (by norm_num)])
    have b : ‖tilt‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> norm_num [tilt,Move.unit]
    have d : ‖gain tilt m‖ ≤ 4*(ρ*√n) := (gain_le _ _).trans (by
      linarith only [mul_le_mul b nm (norm_nonneg _) (by norm_num)])
    rw [norm_smul,norm_eq_abs]
    linarith only [l,a,hr,mul_le_mul hs d (norm_nonneg _) (by norm_num)]
  have e₁ := imb_bound g u
  have e₂ := offset_bound g u
  simp only [u,imb_sub,off_sub,imb_smul,off_smul,(side_coord g).1,(side_coord g).2,
    (axis_coord g).1,(axis_coord g).2,(unit_coord g).1,(unit_coord g).2,
    mul_zero,sub_zero,mul_one,hc,neg_mul,sub_neg_eq_add] at e₁ e₂ nu
  constructor
  · exact e₁.trans (by linarith only [nu,mul_nonneg hr (sqrt_nonneg (n:ℝ))])
  exact e₂.trans (by linarith only [nu,mul_nonneg hr (sqrt_nonneg (n:ℝ))])

theorem Typical.untilted (h : Typical g.z n ρ x y)
    (hc : g.c = 1/12) (hn : 1 ≤ n) (hr : 0 ≤ ρ) :
    |dot (prices g.z) y.gain - dot (prices g.z) x.gain - n*log 2| ≤ 432*ρ ∧
    |imbalance g y.gain - imbalance g x.gain| ≤ 1000*ρ*√n ∧
    |offset g y.gain - offset g x.gain| ≤ 1000*ρ*√n := by
  have e : Typical (g.z + (0:ℝ) • tilt) n ρ x y := by simpa
  simpa using e.tilted hc hn hr (by norm_num)

end BorderRank.Tracking
