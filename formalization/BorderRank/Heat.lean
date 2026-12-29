import BorderRank.TripodEstimates
import BorderRank.Deadlines

/-! # A heat kernel with a reserve for discrete errors
In radial variables u=r/T, r=3‖y‖²/4 and time remaining T,
the heat operator is -∂T + ∂r + r∂rr. Its action on G vanishes.
The wider Gaussian in E pays for errors away from the centre.
The factor (B+r)^(1-δ) pays for them near the centre even far
from a particular deadline. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

def δ : ℝ := 1/64
def a : ℝ := 1-δ
def A : ℝ := 256*(exp 16+100)
def G (T r : ℝ) := exp (-r/T)/T
def H (T r : ℝ) := exp (-r/T/2)/T
def decay (t : ℝ) := t^(-δ)
def E (B T r : ℝ) := decay T*(H T r-A*G T r) -
    (B+r) * decay (B+r) * G T r / T

theorem G_pos {T : ℝ} (ht : 0 < T) (r : ℝ) : 0 < G T r := by unfold G;positivity
theorem H_pos {T : ℝ} (ht : 0 < T) (r : ℝ) : 0 < H T r := by unfold H;positivity
theorem dec_pos {T : ℝ} (ht : 0 < T) : 0 < decay T := rpow_pos_of_pos ht _

theorem wider (u : ℝ) (hu : 0 ≤ u) :
    (1/2 + δ - u/4 + (1+u)/32) * exp (u/2) + 2*u ≤ A*δ := by
  unfold A δ
  rcases le_total u 32 with h|h
  · have e := exp_le_exp.mpr (show u/2 ≤ 16 by linarith)
    linarith only [e,h,mul_nonneg hu (exp_pos (u/2)).le,exp_pos 16]
  have b : 16 ≤ exp (u/2) := by linarith [add_one_le_exp (u/2)]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (u/2)).le,
    mul_le_mul_of_nonneg_left b hu,hu,exp_pos 16]

/-- The normalized generator term of the radial correction. -/
def coefficient (B T r : ℝ) :=
  a*(B+a*r)/(B+r) + (B+r-2*a*r)/T

variable {B T r : ℝ}

theorem dec_mono (hb : 0 < B) (h : B ≤ T) : decay T ≤ decay B :=
  rpow_le_rpow_of_nonpos hb h (by norm_num [δ])

theorem low (hb : 0 < B) (hr : 0 ≤ r) :
    3/4 ≤ a*(B+a*r)/(B+r) := by
  rw [le_div_iff₀ (by positivity)]
  unfold a δ
  linarith

theorem reserve_bound (hb : 0 < B) (ht : 0 < T) (hr : 0 ≤ r) :
    decay (B+r) / 4 - 2*(r/T)*decay T ≤
      coefficient B T r * decay (B+r) := by
  have p := dec_pos (by positivity : 0 < B+r)
  have d := dec_pos ht
  have l := low hb hr
  have u : -(r/T) ≤ (B+r-2*a*r)/T :=
    by rw [← neg_div];apply div_le_div_of_nonneg_right _ ht.le;unfold a δ;linarith
  unfold coefficient
  rcases le_total (r/T) (1/2) with h|h
  · linarith only [mul_le_mul_of_nonneg_right l p.le,mul_le_mul_of_nonneg_right u p.le,
      mul_le_mul_of_nonneg_right h p.le,show 0 ≤ r/T*decay T by positivity]
  have c : T/2 ≤ B+r := by
    rw [le_div_iff₀ ht] at h;linarith
  have e : decay (B+r) ≤ 2*decay T := by
    apply (dec_mono (by positivity) c).trans
    unfold decay
    rw [div_rpow ht.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ d.le
    exact rpow_le_self_of_one_le (by norm_num) (by norm_num [δ])
  linarith only [mul_le_mul_of_nonneg_right l p.le,
    mul_le_mul_of_nonneg_right u p.le,mul_le_mul_of_nonneg_left e (div_nonneg hr ht.le),p]

def source (B T r : ℝ) := (decay (B+r)*G T r/4 +
    (1+r/T)*decay T*H T r/32)/T

def generator (B T r : ℝ) := (decay T*((1/2+δ-r/T/4)*H T r-A*δ*G T r) -
    coefficient B T r * decay (B+r) * G T r)/T

theorem negative (hb : 0 < B) (ht : 0 < T) (hr : 0 ≤ r) :
    generator B T r ≤ -source B T r := by
  have w := wider (r/T) (by positivity)
  have p := G_pos ht r
  have v : H T r = exp (r/T/2)*G T r := by
    unfold H G
    rw [← mul_div_assoc,← exp_add,show r/T/2+-r/T = -r/T/2 by ring]
  unfold generator source
  rw [← neg_div,v]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [mul_le_mul_of_nonneg_right w (mul_pos (dec_pos ht) p).le,
    mul_le_mul_of_nonneg_right (reserve_bound hb ht hr) p.le]

end BorderRank.Tripod.Capped.Heat
