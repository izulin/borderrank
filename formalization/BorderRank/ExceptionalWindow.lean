import BorderRank.ExceptionalPowers

/-! # Uniform target windows on one block -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Filter Planar

variable {k a j : ℕ} {c U R t : ℝ} {H : Arms} {v w : ℝ × ℝ}

structure Room (k : ℕ) (R c U : ℝ) : Prop extends Large k where
  aspect : 1 ≤ R
  small : 100*R^6 ≤ poly k
  low : 112/c ≤ poly k
  strict : 0 < c
  charge : 32*U ≤ poly k
  ample : 10000*(1+Shape.nBound c)^2 ≤ poly k

theorem room_eventually (p : 1 ≤ R) (pc : 0 < c) (U : ℝ) :
    ∀ᶠ k : ℕ in atTop, Room k R c U := by
  filter_upwards [large,poly_large.eventually (eventually_ge_atTop (100*R^6)),
    poly_large.eventually (eventually_ge_atTop (112/c)),
    poly_large.eventually (eventually_ge_atTop (32*U)),
    poly_large.eventually (eventually_ge_atTop (10000*(1+Shape.nBound c)^2))]
    with k hk he hl ht hh
  exact ⟨hk,p,he,hl,pc,ht,hh⟩

namespace Room
variable (r : Room k R c U)
include r
theorem size : R ≤ poly k := by
  linarith only [le_self_pow₀ r.aspect (show (6:ℕ) ≠ 0 by decide),r.small,r.aspect]
theorem scale : 112 ≤ poly k*c := (div_le_iff₀ r.strict).mp r.low
theorem regular (u : Patch H c) : Regular (poly k) (z H) := by
  refine u.regular r.big ?_ ((div_le_iff₀ r.strict).mpr (by linarith only [r.scale]))
  have p : 0 ≤ Shape.nBound c := by unfold Shape.nBound Shape.pBound;positivity
  linarith only [r.ample,p,sq_nonneg (Shape.nBound c)]
theorem slots_le : 112 ≤ slots k*c := by
  rw [slots_cast]
  exact r.scale.trans (mul_le_mul_of_nonneg_right
    (r.toLarge.p_le.trans (le_self_pow₀ (M_ge _) (by decide))) r.strict.le)
theorem far : 2*radius k < M k/2/R := by
  have hR := zero_lt_one.trans_le r.aspect
  apply (lt_div_iff₀ hR).mpr
  rw [← radius_identity k]
  have h := r.size.trans r.toLarge.r_le
  have d : 5 ≤ poly k^4 := (show 5 ≤ poly k by linarith only [r.big]).trans
    (pmono1 _ (by decide))
  linarith only [mul_le_mul_of_nonneg_left h (radius_pos k).le,
    mul_le_mul_of_nonneg_right d (sq_nonneg (radius k)),sq_pos_of_pos (radius_pos k)]
end Room

def aim (k a : ℕ) : ℝ := M k + ((a:ℝ)+1+poly k^2)*radius k^2
def start (k a : ℕ) (w : ℝ × ℝ) : Triple := (aim k a * log 2) • vec w
def need (k : ℕ) (H : Arms) (q x : Triple) := rate H (q-x) - poly k^6500
def center (H : Arms) (q x : Triple) := proj (z H) (q-x)
def lag (H : Arms) (q x : Triple) (y : Position) := coordinate (z H) y - center H q x
def first : Position := ⟨0,0⟩

structure Window (k a : ℕ) (R c U : ℝ) (H : Arms) (w : ℝ × ℝ) (t : ℝ) : Prop where
  room : Room k R c U
  list : a < blocks k
  zone : Zone R w
  coeff : z H = mass (vec w)
  patch : Patch H c
  length : t ∈ Set.Icc (radius k) (2*radius k)

theorem norm_vec (hw : dist v w ≤ width k) : ‖vec v - vec w‖ ≤ width k := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hw
  apply (pi_norm_le_iff_of_nonneg (width_bounds _).1.le).mpr
  intro i
  rw [norm_eq_abs,Pi.sub_apply]
  rcases leg_cases i with rfl|rfl|rfl
  · exact hw.2
  · simpa [vec] using (width_bounds k).1.le
  exact hw.1

theorem target_near (q : Triple) (ht : t ∈ Set.Icc (radius k) (2*radius k)) :
    ‖target q t-q‖ ≤ 2*radius k := by
  have hp := radius_pos k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_eq_abs,Pi.sub_apply,target]
  split
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (hp.trans_le ht.1)]
    exact ht.2
  simp [hp.le]

theorem logs_near (ha : a < blocks k) (hj : block k a j) (hw : dist v w ≤ width k) :
    ‖logs v j - logs w j‖ ≤ 2*radius k := by
  have h : logs v j - logs w j = (j*log 2) • (vec v - vec w) := by
    rw [smul_sub];rfl
  have jl := scale_bounds ha hj
  rw [h,norm_smul,norm_eq_abs,abs_of_pos (Stop.log_pos jl.2.2)]
  have e : (j:ℝ)*log 2 ≤ 2*M k :=
    (mul_le_of_le_one_right (by positivity) Clock.logtwo.2).trans jl.2.1
  have hm := M_pos k
  apply (mul_le_mul e (norm_vec hw) (norm_nonneg _) (by positivity)).trans_eq
  rw [width]
  field_simp

def offset (k a j : ℕ) := (aim k a - j)*log 2

theorem aim_ge (k a : ℕ) : M k ≤ aim k a :=
  le_add_of_nonneg_right (by positivity)

theorem offset_bounds (hj : block k a j) :
    poly k^2*radius k^2/2 ≤ offset k a j ∧ offset k a j ≤ 2*(poly k^2*radius k^2) := by
  have low : poly k^2*radius k^2 ≤ aim k a-j := by
    unfold aim;linarith only [hj.2]
  have upper : aim k a-j ≤ 2*(poly k^2*radius k^2) := by
    unfold aim
    linarith only [hj.1,le_mul_of_one_le_left (sq_nonneg (radius k))
      (one_le_pow₀ (n:=2) (poly_ge k))]
  unfold offset
  constructor
  · linarith only [mul_le_mul low Clock.logtwo.1 (by norm_num)
      ((show 0 ≤ poly k^2*radius k^2 by positivity).trans low)]
  exact (mul_le_of_le_one_right ((show 0 ≤ poly k^2*radius k^2 by positivity).trans low)
    Clock.logtwo.2).trans upper

namespace Window
variable (u : Window k a R c U H w t)
include u

theorem exact : vec w = W (vec w) • side (z H) := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,u.coeff,u.zone.vector.log_side]

theorem rate_exact (b : ℝ) : rate H (b • vec w) = b * W (vec w) := by
  rw [rate_eq,dot_smul]
  have he : dot (prices (z H)) (vec w) = W (vec w) := by
    nth_rw 1 [u.exact]
    rw [dot_smul,← gain_self,price_gain _ _ (z_pos H) (z_sum H),show total (z H)=1 from z_sum H,mul_one]
  rw [he]

theorem price : 1 ≤ W (vec w) ∧ W (vec w) ≤ 3*R^6 := by
  have he := u.zone.vector.log_side 1
  rw [← u.coeff] at he
  have hu := u.patch.dir.side_le 1
  change |side (z H) 1| ≤ 1 at hu
  change side (z H) 1 * W (vec w) = 1 at he
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu)
      u.zone.vector.price.le,he]
  unfold W
  norm_num [vec,curve] at *
  convert u.zone.curve_bound using 1
  unfold curve
  ring

theorem project (b : ℝ) : proj (z H) (b • vec w) = 0 := by
  have he : b • vec w = gain (z H) ((b*W (vec w)) • z H) := by
    rw [gain_smul,gain_self,← smul_smul,← u.exact]
  rw [he,proj_gain _ _ (z_pos H) (z_sum H),total_smul,show total (z H)=1 from z_sum H,
    mul_one,sub_self]

theorem off (hj : block k a j) (hv : dist v w ≤ width k) :
    ‖(target (start k a w) t - logs v j) - offset k a j • vec w‖ ≤ 4*radius k := by
  have he : (target (start k a w) t - logs v j) - offset k a j • vec w =
      (target (start k a w) t-start k a w) - (logs v j-logs w j) := by
    rw [offset,sub_mul,sub_smul]
    change (_ - _) - (start k a w-logs w j) = _
    abel
  rw [he]
  linarith only [norm_sub_le (target (start k a w) t-start k a w) (logs v j-logs w j),
    target_near (start k a w) u.length,logs_near u.list hj hv]

end Window
end BorderRank.Exceptional.Stop
