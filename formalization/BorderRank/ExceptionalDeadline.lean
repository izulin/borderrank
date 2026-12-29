import BorderRank.ExceptionalWindow

/-! # The time and distance of each witness at entry -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Filter Planar
variable {k a j : ℕ} {c U R t : ℝ} {H : Arms} {v w : ℝ × ℝ}

theorem cost_dist {x y : Triple} (h : Arms) (hu : ‖prices (z h)‖ ≤ poly k)
    (hx : ‖x-y‖ ≤ 4*radius k) :
    |rate h x-rate h y| ≤ 12*poly k*radius k := by
  rw [← rate_sub,rate_eq]
  exact (dot_le _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)) hx (norm_nonneg _)
    (by have := poly_pos k;positivity)).trans_eq (by ring))

theorem all_time (f : Large k) : poly k^3*radius k^2 ≤ M k :=
  f.rounds_bound.1.trans (f.rounds_small.trans (by linarith only [M_pos k]))

theorem unit_le (i : Leg) : ‖Move.unit i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [norm_eq_abs,Move.unit]
  split <;> norm_num

theorem total_proj (u : Patch H c) (x : Triple) : total (proj (z H) x) = 0 := by
  have e := total_coordinate u.dir.positive u.dir.normalized (⟨0,x⟩ : Position)
  simp only [coordinate,total_sub,total_add,total_unit,Patch.dir,show total (z H)=1 from z_sum H] at e
  linarith only [e]

theorem total_lag (u : Patch H c) (q x : Triple) (y : Position) :
    total (lag H q x y) = 0 := by
  rw [lag,total_sub,total_coordinate (z_pos H) (z_sum H),center,total_proj u,sub_self]

theorem lag_step (h : Arms) (q x : Triple) (y y' : Position) :
    lag h q x y' = lag h q x y + step (z h) y y' := by
  unfold lag Planar.step
  abel

namespace Window
variable (u : Window k a R c U H w t)
include u

theorem regular : Regular (poly k) (z H) := u.room.regular u.patch

theorem goal : Pos (target (start k a w) t) ∧
    M k/4 ≤ rate H (target (start k a w) t) := by
  have lo := (M_pos k).le
  have hu : M k/2 ≤ aim k a*log 2 := by
    linarith only [mul_le_mul (aim_ge k a) Clock.logtwo.1 (by norm_num) (lo.trans (aim_ge _ _))]
  have ht := u.length.2.trans_lt u.room.far
  have hr := u.zone.pos
  constructor
  · intro i
    have h := mul_le_mul hu (u.zone.bounds i).1 (by positivity) (by linarith only [hu,lo])
    rw [← div_eq_mul_one_div] at h
    unfold target start
    rw [Pi.smul_apply,smul_eq_mul]
    split
    · exact sub_pos.mpr (ht.trans_le h)
    exact (div_pos (div_pos (M_pos k) (by norm_num)) hr).trans_le h
  have e : ‖target (start k a w) t-start k a w‖ ≤ 4*radius k :=
    (target_near _ u.length).trans (by linarith only [radius_pos k])
  have b := (abs_le.mp (cost_dist H u.regular.price_bound e)).1
  unfold start at b
  rw [u.rate_exact] at b
  have le : 48*poly k ≤ radius k := by
    have f := pmul u.room.big (by norm_num : (48:ℝ) ≤ 10^40) (by decide : 1 < (8000:ℕ))
    rw [pow_one] at f
    exact f.trans u.room.base
  have hm : radius k^2 ≤ M k := (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (poly_ge k))).trans_eq (radius_identity k)
  unfold start
  linarith only [b,mul_le_mul hu u.price.1 zero_le_one (by linarith only [hu,lo]),hm,
    mul_le_mul_of_nonneg_right le (radius_pos k).le]

theorem needs (hj : block k a j) (hv : dist v w ≤ width k) :
    poly k^2*radius k^2/4 ≤ need k H (target (start k a w) t) (logs v j) ∧
    need k H (target (start k a w) t) (logs v j) ≤ poly k^3*radius k^2 := by
  have b := abs_le.mp (cost_dist H u.regular.price_bound (u.off hj hv))
  rw [u.rate_exact] at b
  have p := poly_pos k
  have r := radius_pos k
  have low : 0 ≤ poly k^2*radius k^2/2 := by positivity
  have e₁ := mul_le_mul (offset_bounds hj).1 u.price.1 zero_le_one
    (low.trans (offset_bounds hj).1)
  have e₂ := mul_le_mul (offset_bounds hj).2 u.price.2 u.zone.vector.price.le (by positivity)
  have err : 12*poly k*radius k+poly k^6500 ≤ poly k^2*radius k^2/4 := by
    have hq := u.room.toLarge.radius_ge (by decide : 6500 ≤ 8000)
    have hl := one_le_mul_of_one_le_of_one_le (poly_ge k) u.room.toLarge.radius_one
    have hb : 100 ≤ poly k*radius k :=
      (show 100 ≤ poly k by linarith only [u.room.big]).trans
        (le_mul_of_one_le_right p.le u.room.toLarge.radius_one)
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ poly k*radius k by positivity),
      hq,le_mul_of_one_le_left r.le (poly_ge k),hl]
  unfold need
  constructor
  · linarith only [b,e₁,err]
  linarith only [b,e₂,err,show 0 ≤ poly k^6500 by positivity,
    mul_le_mul_of_nonneg_right u.room.small (show 0 ≤ poly k^2*radius k^2 by positivity),
    mul_le_mul_of_nonneg_right u.room.big (show 0 ≤ poly k^2*radius k^2 by positivity),
    show 0 ≤ poly k^2*radius k^2 by positivity]

theorem lag_initial (hj : block k a j) (hv : dist v w ≤ width k) :
    radial (z H) (lag H (target (start k a w) t) (logs v j) first) ≤
      need k H (target (start k a w) t) (logs v j) := by
  let q := target (start k a w) t
  have pr := proj_le (z H) ((q-logs v j)-offset k a j • vec w)
  have h₁ := pr.trans (mul_le_mul u.patch.dir.proj_le (u.off hj hv) (norm_nonneg _)
    ((normProj_nonneg _).trans u.patch.dir.proj_le))
  rw [proj_sub,u.project,sub_zero] at h₁
  change ‖center H q (logs v j)‖ ≤ Shape.nBound c * (4*radius k) at h₁
  have h₂ : ‖coordinate (z H) first‖ ≤ 2 := by
    have n : proj (z H) 0 = 0 := by ext;simp [proj,dot]
    change ‖proj (z H) 0 + Move.unit 0 - z H‖ ≤ 2
    rw [n,zero_add]
    linarith only [norm_sub_le (Move.unit 0) (z H),unit_le 0,u.regular.zle]
  have hl : ‖lag H q (logs v j) first‖ ≤ 4 * (1+Shape.nBound c) * radius k := by
    unfold lag
    linarith only [norm_sub_le (coordinate (z H) first) (center H q (logs v j)),
      h₁,h₂,u.room.toLarge.radius_one]
  apply (u.regular.radial_upper _).trans
  apply le_trans _ (u.needs hj hv).1
  have hp := poly_pos k
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2) hp.le,
    mul_le_mul_of_nonneg_right u.room.ample (show 0 ≤ poly k*radius k^2 by positivity),
    show 0 ≤ poly k^2*radius k^2 by positivity]

theorem time_initial (hj : block k a j) (hv : dist v w ≤ width k) :
    poly k^6400 ≤ need k H (target (start k a w) t) (logs v j) := by
  have hp : 4 ≤ poly k^2 :=
    (show 4 ≤ poly k by linarith only [u.room.big]).trans (pmono1 _ (by decide))
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (radius k)),
    (u.needs hj hv).1,u.room.toLarge.radius_ge (by decide : 6400 ≤ 8000),
    le_self_pow₀ u.room.toLarge.radius_one (show (2:ℕ) ≠ 0 by decide)]

end Window
end BorderRank.Exceptional.Stop
