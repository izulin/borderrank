import BorderRank.Rectangle
import BorderRank.Thin

/-! # Converting a logarithmic width deficit to an occupation deviation
The scale in the thin product construction is half of the area logarithm
in bits. The displayed error in the manuscript uses natural logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.TailScale
open Real

def base (M : ℝ) := 1/(2*(M+1))
def rate (M : ℝ) := 1/(65536*(M+1)^2)
def scale (w : ℝ) := w/(2*log 2)
def deficit (u y w : ℝ) := u*y/√w/log 2
def tail (s d : ℝ) := exp (-(d^2/(65536*s))) + 1/s

variable {M w x y u : ℝ} {N : ℕ}

theorem base_bounds (hm : 1 ≤ M) : 0 < base M ∧ base M ≤ 1/4 := by
  have hp : 0 < M := by linarith
  unfold base
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem rate_pos (hm : 1 ≤ M) : 0 < rate M := by
  have hp : 0 < M := by linarith
  unfold rate
  positivity

theorem logtwo_pos : 0 < log 2 := by exact log_pos (by norm_num)
theorem logtwo_le : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem aspect (hm : 1 ≤ M) (py : 0 < y) (hx : y ≤ x) (hr : x ≤ M*y)
    (ew : w = x+y) : 2*base M ≤ y/w ∧ y/w ≤ 1-2*base M := by
  have hp : 0 < M := by linarith
  have hw : 0 < w := by linarith
  refine ⟨?_,le_trans (b:=1/2) ?_ (by linarith [(base_bounds hm).2])⟩
  · unfold base
    field_simp
    linarith
  · rw [div_le_iff₀ hw]
    linarith

theorem deficit_bounds (py : 0 < y) (hx : y ≤ x) (ew : w = x+y) (hu : 1 ≤ u)
    (hz : log N ≤ x*y/w - u*y/√w) : 0 ≤ deficit u y w ∧ deficit u y w ≤ scale w := by
  have hw : 0 < w := by linarith
  have ll := log_natCast_nonneg N
  have hp := logtwo_pos
  have h₁ : x*y/w ≤ w/2 := by
    rw [div_le_iff₀ hw]
    linarith only [congrArg (fun t : ℝ => t^2) ew,sq_nonneg x,sq_nonneg y]
  have pu : 0 < u := by linarith
  unfold deficit scale
  rw [show w/(2*log 2) = w/2/log 2 by ring]
  exact ⟨by positivity, div_le_div_of_nonneg_right (by linarith) hp.le⟩

theorem deficit_tail (hm : 1 ≤ M) (py : 0 < y) (hx : y ≤ x) (hr : x ≤ M*y)
    (ew : w = x+y) (u : ℝ) :
    tail (scale w) (deficit u y w) ≤ 2*(exp (-(rate M*u^2))+1/w) := by
  have hp : 0 < M := by linarith
  have hw : 0 < w := by linarith
  have hl := logtwo_pos
  have h₀ : 1/(M+1) ≤ y/w := by
    field_simp
    linarith
  have h₁ : rate M*u^2 ≤ deficit u y w^2/(65536*scale w) := by
    have h₂ : rate M*u^2 ≤ (y/w)^2*u^2/65536 := by
      have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ 2) (sq_nonneg u)
      rw [show rate M = (1/(M+1))^2 / 65536 by unfold rate;field_simp,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h₃ (by norm_num)
    refine h₂.trans ?_
    have h₄ : deficit u y w^2/(65536*scale w) = (2/log 2)*((y/w)^2*u^2/65536) := by
      unfold deficit scale
      field_simp
      rw [sq_sqrt hw.le]
    rw [h₄]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div hl).mpr (by linarith [logtwo_le]))
  have h₂ : 1/scale w ≤ 2*(1/w) := by
    unfold scale
    field_simp
    linarith [logtwo_le]
  unfold tail
  linarith only [h₂,exp_le_exp.mpr (neg_le_neg h₁),exp_pos (-(rate M*u^2))]

theorem pow_size (pn : 0 < N) {t : ℝ} (h : log N = t*log 2) :
    ⌈(2:ℝ)^t⌉₊ = N := by
  rw [rpow_def_of_pos (by norm_num),mul_comm,← h,exp_log (by positivity),Nat.ceil_natCast]

theorem pow_le_size (pn : 0 < N) {t : ℝ} (h : log N ≤ t*log 2) :
    N ≤ ⌈(2:ℝ)^t⌉₊ := by
  rw [rpow_def_of_pos (by norm_num),mul_comm]
  exact Nat.cast_le (α:=ℝ) |>.mp
    (((log_le_iff_le_exp (by positivity)).mp h).trans (Nat.le_ceil _))

theorem dimensions {U V N : ℕ} (pu : 0 < U) (pv : 0 < V) (pn : 0 < N)
    (ex : x = log U) (ey : y = log V) (ew : w = x+y) (hw : 0 < w)
    (hz : log N ≤ x*y/w - u*y/√w) :
    ⌈(2:ℝ)^(2*(1-y/w)*scale w)⌉₊ = U ∧
    ⌈(2:ℝ)^(2*(y/w)*scale w)⌉₊ = V ∧
    N ≤ ⌈(2:ℝ)^(2*(y/w)*(1-y/w)*scale w + -deficit u y w)⌉₊ ∧
    (2:ℝ)^(2*scale w) = (U:ℝ)*V := by
  have hl := logtwo_pos
  refine ⟨pow_size pu ?_,pow_size pv ?_,pow_le_size pn (hz.trans_eq ?_),?_⟩
  · rw [← ex]
    unfold scale
    field_simp
    linarith
  · rw [← ey]
    unfold scale
    field_simp
  · unfold scale deficit
    rw [add_mul,neg_mul,div_mul_cancel₀ _ hl.ne',← sub_eq_add_neg]
    congr 1
    field_simp
    linear_combination -y*ew
  · rw [rpow_def_of_pos (by norm_num),show log 2 * (2*scale w) = w by unfold scale;field_simp,
      ew,ex,ey,exp_add,exp_log (by positivity),exp_log (by positivity)]

theorem large {L : ℝ} (h : max 1 (L*(2*log 2)) ≤ w) : 0 < w ∧ L ≤ scale w :=
  ⟨zero_lt_one.trans_le (le_trans (le_max_left _ _) h),
    (le_div_iff₀ (mul_pos (by norm_num) logtwo_pos)).mpr (le_trans (le_max_right _ _) h)⟩

theorem tail_small {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (h : tail s d ≤ 1/6) :
    √s ≤ d := by
  have h₁ := add_one_le_exp (-(d^2/(65536*s)))
  have h₂ : 1 ≤ d^2/(65536*s) * 2 := by
    unfold tail at h
    linarith only [h,h₁,show 0 < 1/s by positivity]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₂
  exact (sqrt_le_iff).mpr ⟨hd,by linarith only [h₂,hs]⟩

end BorderRank.TailScale
