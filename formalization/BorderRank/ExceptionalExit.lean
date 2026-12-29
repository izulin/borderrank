import BorderRank.ExceptionalDeadline

/-! # An accepted local target pays the full stopped price -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Filter Planar

variable {k N : ℕ} {c U R t u : ℝ} {H : Arms} {q x : Triple} {y : Position}
    {a : Size} {S : Triple → Prop}

theorem lag_bound (f : Large k) (h : Regular (poly k) (z H))
    (d : radial (z H) (lag H q x y) ≤ poly k^2*t)
    (ht : t ≤ poly k^6400 + span k) :
    ‖lag H q x y‖ ≤ poly k^3202 := by
  apply le_of_sq_le_sq _ (pow_pos (poly_pos k) _).le
  have h₁ : t ≤ 2*poly k^6400 := by
    linarith only [ht,f.span_high,pmono k (by decide : 30 ≤ 6400)]
  have h₂ : 8*poly k^6402 ≤ poly k^6404 := pmul f.big (by norm_num) (by decide)
  linarith only [h.radial_lower (lag H q x y),d,mul_le_mul_of_nonneg_left h₁
    (sq_nonneg (poly k)),h₂]

theorem stop_time (f : Large k)
    (hu : |excess H u y| ≤ poly k^2/8)
    (ht : need k H q x - u ∈ Set.Icc (poly k^6400) (poly k^6400 + span k)) :
    poly k^6500 ≤ rate H (q-y.gain-x) ∧ rate H (q-y.gain-x) ≤ poly k^6501 := by
  have h₁ : 4*poly k^6500 ≤ poly k^6501 := pmul f.big (by norm_num) (by decide)
  unfold need at ht
  rw [sub_right_comm,rate_sub]
  unfold excess at hu
  constructor <;> linarith only [ht.1,ht.2,abs_le.mp hu,h₁,f.span_high,
    pmono k (by decide : 2 ≤ 6400),pmono k (by decide : 30 ≤ 6400),
    pmono k (by decide : 6400 ≤ 6500),sq_nonneg (poly k)]

theorem near_center (h : Patch H c) (y : Position) (q x : Triple) (i : Leg) :
    |(q-y.gain-x) i-side (z H) i*rate H (q-y.gain-x)| ≤ 4*(‖lag H q x y‖+2) := by
  have he : proj (z H) (q-y.gain-x) =
      Move.unit y.out-z H-lag H q x y := by
    rw [sub_right_comm,proj_sub,lag,center,coordinate]
    abel
  have h₁ := (norm_sub_le (Move.unit y.out) (z H)).trans
    ((add_le_add (unit_le _) h.dir.small).trans (by norm_num : (1:ℝ)+1 ≤ 2))
  have h₂ : ‖proj (z H) (q-y.gain-x)‖ ≤ ‖lag H q x y‖+2 := by
    rw [he]
    linarith only [h₁,norm_sub_le (Move.unit y.out-z H) (lag H q x y)]
  have h₃ := (coord_le _ i).trans (gain_le (z H) (proj (z H) (q-y.gain-x)))
  have h₄ := h.dir.recover (q-y.gain-x)
  simp only [Patch.dir] at h₄
  rw [h₄,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (dot _ _),← rate_eq] at h₃
  exact h₃.trans (mul_le_mul ((mul_le_mul_of_nonneg_left h.dir.small (by norm_num :
    (0:ℝ) ≤ 4)).trans_eq (mul_one _)) h₂ (norm_nonneg _) (by norm_num))

theorem close_hit (r : Room k R c U) (h : Patch H c)
    (ht : poly k^6500 ≤ rate H (q-y.gain-x))
    (hg : ‖lag H q x y‖ ≤ poly k^3202) :
    Close H (q-y.gain-x) c (rate H (q-y.gain-x)) 1 := by
  let d := rate H (q-y.gain-x)
  have hp := poly_pos k
  have hd : 0 < d := (pow_pos hp _).trans_le ht
  have hs := sqrt_pos.mpr hd
  have hi : poly k^3250 ≤ √d := (le_sqrt (by positivity) hd.le).mpr
    (by rw [← pow_mul]; exact ht)
  refine ⟨h.pos,h.small,h.low,h.high,hd,zero_le_one,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hs]
    linarith only [r.scale,mul_le_mul_of_nonneg_left
      ((pmono1 _ (by decide)).trans hi) h.pos.le]
  intro i
  have h₁ : 1 ≤ poly k^2*side (z H) i := by
    have h₂ := mul_le_mul_of_nonneg_left (h.dir.side_ge i) (sq_nonneg (poly k))
    simp only [Patch.dir] at h₂
    linarith only [h₂,pow_le_pow_left₀ (by norm_num) r.scale 2]
  have h₃ : 4*(‖lag H q x y‖+2)*poly k^2 ≤ √d := by
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (poly k)),hi,
      pmul r.big (by norm_num : (12:ℝ) ≤ 10^40) (by decide : 3204 < 3250),
      pmono k (by decide : 2 ≤ 3204)]
  apply (near_center h y q x i).trans
  change _ ≤ 1/√d*(side (z H) i*d)
  rw [show 1/√d*(side (z H) i*d) = side (z H) i * √d by
    field_simp; rw [sq_sqrt hd.le,mul_comm]]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ hs.le]

theorem accept (r : Room k R c U) (h : Patch H c) (hx : S x)
    (hu : |excess H u y| ≤ poly k^2/8)
    (ht : need k H q x - u ∈ Set.Icc (poly k^6400) (poly k^6400 + span k))
    (hg : ‖lag H q x y‖ ≤ poly k^3202)
    (ha : 2 ≤ a 0 ∧ ∀ i, (N:ℝ)*exp (-u) ≤ poly k*a i) :
    Trial H k 7000 N c U 1 S q a y (exp (excess H u y)) := by
  obtain ⟨lo,hi⟩ := stop_time r.toLarge hu ht
  exact .hit hx (r.charge.trans ((pmono1 _ (by decide)).trans lo))
    (hi.trans (pmono _ (by decide))) (close_hit r h lo hg) hu ha.1 (fun i _ => ha.2 i)

end BorderRank.Exceptional.Stop
