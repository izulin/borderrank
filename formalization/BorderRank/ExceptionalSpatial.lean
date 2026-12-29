import BorderRank.ExceptionalExit

/-! # Spatial resolution at one dyadic remaining-time scale -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar
variable {k a i j : ℕ} {c U R t s u : ℝ} {H : Arms} {v w v' : ℝ × ℝ} {q : Triple}
    {y : Position} {x x' : Triple}

structure Local (k : ℕ) (H : Arms) (q : Triple) (u s : ℝ) (y : Position) (x : Triple) :
    Prop where
  time : need k H q x - u ∈ Set.Icc s (2*s)
  norm : ‖lag H q x y‖ ≤ 4*poly k*√s

namespace Local

theorem stamp (h : Local k H q u s y x) (h' : Local k H q u s y x') :
    |rate H (x-x')| ≤ 2*s := by
  have v := h.time
  have v' := h'.time
  unfold need at v v'
  rw [rate_sub] at v v' ⊢
  rw [abs_le]
  constructor <;> linarith only [v.1,v.2,v'.1,v'.2]

theorem side_error (p : Patch H c)
    (h : Local k H q u s y x) (h' : Local k H q u s y x') (l : Leg) :
    |(x l-x' l)-rate H (x-x')*side (z H) l| ≤ 32*poly k*√s := by
  have he : proj (z H) (x-x') = lag H q x y - lag H q x' y := by
    unfold lag center
    rw [proj_sub,proj_sub,proj_sub]
    abel
  have hu : ‖proj (z H) (x-x')‖ ≤ 8*poly k*√s := by
    rw [he]
    linarith only [norm_sub_le (lag H q x y) (lag H q x' y),h.norm,h'.norm]
  have e := p.dir.recover (x-x')
  simp only [Patch.dir] at e
  rw [rate_eq]
  change |(x-x'-dot (prices (z H)) (x-x') • side (z H)) l| ≤ _
  rw [← e]
  apply ((coord_le _ _).trans (gain_le _ _)).trans
  linarith only [hu,mul_le_mul_of_nonneg_right (show ‖z H‖ ≤ 1 from p.dir.small) (norm_nonneg (proj (z H) (x-x')))]

end Local

theorem vec_width (hw : dist v w ≤ width k) (i : Leg) :
    |vec v i - vec w i| ≤ width k :=
  (coord_le _ i).trans (norm_vec hw)

theorem isotropic (win : Window k a R c U H w t) (hv : dist v' w ≤ width k)
    (l : Leg) : |side (z H) l - vec v' l*side (z H) 1| ≤ width k := by
  have e : vec w l * side (z H) 1 = side (z H) l := by
    have a := win.zone.vector.log_side 1
    have b := win.zone.vector.log_side l
    rw [← win.coeff] at a b
    change side (z H) 1 * W (vec w) = 1 at a
    rw [← b,mul_assoc,mul_comm (W _),a,mul_one]
  rw [← e,← sub_mul,abs_mul]
  have hz := win.patch.dir.side_le 1
  exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans
    (by rw [abs_sub_comm];exact vec_width hv l)

theorem coordinate_error (win : Window k a R c U H w t)
    (hs : 1 ≤ s) (hu : s ≤ M k)
    (hv : Zone R v') (hw : dist v' w ≤ width k)
    (h : Local k H q u s y (logs v i)) (h' : Local k H q u s y (logs v' j))
    (l : Leg) :
    |(logs v i l-logs v' j l)-vec v' l*(logs v i 1-logs v' j 1)| ≤
      100*poly k^2*√s := by
  let d := rate H (logs v i-logs v' j)
  let X (l : Leg) := logs v i l-logs v' j l
  let g := side (z H)
  have b₁ : |X l-d*g l| ≤ 32*poly k*√s := h.side_error win.patch h' l
  have b₂ : |vec v' l*(X 1-d*g 1)| ≤ poly k*(32*poly k*√s) := by
    rw [abs_mul,abs_of_pos (hv.vector _)]
    exact mul_le_mul ((hv.bounds _).2.trans win.room.size) (h.side_error win.patch h' 1)
      (abs_nonneg _) (poly_pos k).le
  have b₃ : |d*(g l-vec v' l*g 1)| ≤ 2*√s := by
    rw [abs_mul]
    have w₁ : 0 ≤ s := zero_le_one.trans hs
    apply (mul_le_mul (h.stamp h') (isotropic win hw l) (abs_nonneg _) (by positivity)).trans
    have b : √s*width k ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow,sq_sqrt w₁,one_pow,mul_comm]
      exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (width_sq _)
    have e := mul_le_mul_of_nonneg_left b (sqrt_nonneg s)
    rw [← mul_assoc,← sq,sq_sqrt w₁] at e
    linarith only [e]
  change |X l-vec v' l*X 1| ≤ _
  rw [abs_le]
  have hh := mul_le_mul_of_nonneg_right (pmono1 k (by decide : (2:ℕ) ≠ 0)) (sqrt_nonneg s)
  have he := le_mul_of_one_le_left (sqrt_nonneg s) (one_le_pow₀ (n:=2) (poly_ge k))
  constructor <;> linarith only [abs_le.mp b₁,abs_le.mp b₂,abs_le.mp b₃,hh,he,sqrt_nonneg s]

theorem spatial (win : Window k a R c U H w t)
    (hs : 1 ≤ s) (hu : s ≤ M k) (hi : block k a i)
    (hv : Zone R v') (hw : dist v' w ≤ width k)
    (h : Local k H q u s y (logs v i)) (h' : Local k H q u s y (logs v' j))
    (l : Leg) : M k*|vec v l-vec v' l| ≤ 200*poly k^2*√s := by
  have e : (logs v i l-logs v' j l)-vec v' l*(logs v i 1-logs v' j 1) =
      ((i:ℝ)*log 2)*(vec v l-vec v' l) := by
    have v₁ : vec v 1 = 1 := rfl
    have v₂ : vec v' 1 = 1 := rfl
    unfold logs
    rw [v₁,v₂]
    ring
  have p := scale_bounds win.list hi
  have b := coordinate_error win hs hu hv hw h h' l
  rw [e,abs_mul,abs_of_pos (Stop.log_pos p.2.2)] at b
  have u := mul_le_mul p.1 Clock.logtwo.1 (by norm_num) (Nat.cast_nonneg (α:=ℝ) i)
  linarith only [b,mul_le_mul_of_nonneg_right u (abs_nonneg (vec v l-vec v' l))]

end BorderRank.Exceptional.Stop
