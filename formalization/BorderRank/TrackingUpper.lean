import BorderRank.RectUpper
import BorderRank.DensityCrop

/-! Theorem 4.5. The moving width and the cost of a single product. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace BorderRank.Tracking
open Real Filter Density Steering
universe u

def beta (α j : ℝ) := 1 / 2 + j^α / j

def omega (b : ℝ) := 2 + (b - 1/2)^2 / b

def width (α : ℝ) (N : ℕ) := ⌈(N:ℝ)^beta α (logSize N)⌉₊

def price (α : ℝ) (N : ℕ) := (N:ℝ)^omega (beta α (logSize N))

def scale (α j : ℝ) := j ^ (α - 1/2)

def cost (F : Type u) [Field F] (α : ℝ) (N r : ℕ) : ℝ :=
  br (batch r (mm F N (width α N) N))

theorem dyadic (j : ℕ) : logSize (2^j) = j := by
  unfold logSize
  push_cast
  rw [log_pow]
  exact mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem width_formula (α : ℝ) {N : ℕ} (hN : 1 < N) :
    width α N = ⌈√(N:ℝ) * 2 ^ (logSize N)^α⌉₊ := by
  have hn : 0 < (N:ℝ) := by positivity
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hx : 0 < log N := log_pos (by exact_mod_cast hN)
  rw [width,beta,rpow_add hn,← sqrt_eq_rpow,rpow_def_of_pos hn,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 3
  unfold logSize
  field_simp

theorem beta_gt (α : ℝ) {j : ℝ} (hj : 0 < j) : 1 / 2 < beta α j := by
  unfold beta
  exact lt_add_of_pos_right _ (by positivity)

theorem beta_le {α : ℝ} (ha : α < 1) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ 1 ≤ logSize N ∧ beta α (logSize N) ≤ 1 := by
  have ht : Tendsto logSize atTop atTop :=
    log_nat_atTop.atTop_div_const (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1/(1-α)))] with N hN hj he
  refine ⟨hN,hj,?_⟩
  have hp : 0 < logSize N := by linarith
  have hl : 1 ≤ log (logSize N) * (1-α) := (div_le_iff₀ (by linarith : 0 < 1-α)).mp he
  have h : 2 ≤ logSize N ^ (1-α) := by
    rw [rpow_def_of_pos hp]
    linarith [add_one_le_exp (log (logSize N)*(1-α))]
  rw [rpow_sub hp,rpow_one,le_div_iff₀ (by positivity)] at h
  rw [beta,← le_sub_iff_add_le',div_le_iff₀ hp]
  linarith

theorem curve_formula {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    Tripod.curve x x (x*b) = x * omega b := by
  unfold Tripod.curve omega
  field_simp
  ring

theorem excess (α : ℝ) {N : ℕ} (h : 0 < logSize N) :
    log N * omega (beta α (logSize N)) - (log N + log N) =
      log 2 * scale α (logSize N)^2 / beta α (logSize N) := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hx : log N = logSize N * log 2 := (div_mul_cancel₀ _ ht.ne').symm
  have hb : 0 < beta α (logSize N) := by linarith [beta_gt α h]
  rw [hx,omega,scale,rpow_sub h,← sqrt_eq_rpow,div_pow,sq_sqrt h.le,
    show beta α (logSize N) - 1/2 = (logSize N)^α / logSize N by unfold beta;ring]
  field_simp
  ring

theorem excess_le (α : ℝ) {N : ℕ} (h : 0 < logSize N) :
    log N * omega (beta α (logSize N)) - (log N + log N) ≤
      2 * scale α (logSize N)^2 := by
  rw [excess α h]
  have hp := beta_gt α h
  rw [div_le_iff₀ (by linarith : 0 < beta α (logSize N))]
  linarith only [mul_le_mul_of_nonneg_right
    (show log 2 ≤ 2 * beta α (logSize N) by linarith [Clock.logtwo.2])
    (sq_nonneg (scale α (logSize N)))]

theorem upper (thin : ThinBound.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ (α : ℝ) (N : ℕ), 1 < N → 0 < logSize N → beta α (logSize N) ≤ 1 →
      (br (mm F N (width α N) N):ℝ) ≤
        C * price α N * (1 + 2 * scale α (logSize N)) := by
  obtain ⟨C,hc,b⟩ := rect_log thin 1 le_rfl
  refine ⟨C,hc,?_⟩
  intro F _ _ α N hN h hb
  have hn : 0 < (N:ℝ) := by positivity
  have hx : 0 < log N := log_pos (by exact_mod_cast hN)
  have hy := beta_gt α h
  have hp : 0 < beta α (logSize N) := by linarith
  have hs : log N * beta α (logSize N) ≤ log N := mul_le_of_le_one_right hx.le hb
  have st : log N * log N < log N * beta α (logSize N) * (log N + log N) := by
    nlinarith only [mul_lt_mul_of_pos_left hy (sq_pos_of_pos hx)]
  have u := b (F := F) (log N) (log N) _ (by positivity) hs hs (by simp) (by simp)
  simp only [ite_eq_left st,Edge.shapeRank,exp_log hn,Nat.ceil_natCast,curve_formula hx hp] at u
  have he : exp (log N * omega (beta α (logSize N))) = price α N :=
    (rpow_def_of_pos hn _).symm
  have hw : exp (log N * beta α (logSize N)) = (N:ℝ)^(beta α (logSize N)) :=
    (rpow_def_of_pos hn _).symm
  rw [he,hw] at u
  rw [← br_one,rotate_eq F 1 N N (width α N),br_one]
  refine u.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by unfold price;positivity))
  have ps : 0 < scale α (logSize N) := by unfold scale;positivity
  exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [excess_le α h]⟩


theorem price_upper {α : ℝ} (ha : α ≤ 1/2) {N : ℕ} (hN : 1 < N)
    (hj : 1 ≤ logSize N) : price α N ≤ exp 2 * (N:ℝ)^2 := by
  have hp : 0 < logSize N := lt_of_lt_of_le zero_lt_one hj
  have hs : scale α (logSize N) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hj (by linarith)
  have ps : 0 < scale α (logSize N) := by unfold scale;positivity
  have hn : 0 < (N:ℝ) := by positivity
  rw [price,rpow_def_of_pos hn,← Real.exp_log hn]
  rw [log_exp,← Real.exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  nlinarith [excess_le α hp]

theorem bounded (thin : ThinBound.{u}) {α : ℝ} (ha : α ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {F : Type u} [Field F] [Infinite F],
      (N:ℝ)^2 ≤ br (mm F N (width α N) N) ∧
      (br (mm F N (width α N) N):ℝ) ≤ C * (N:ℝ)^2 := by
  obtain ⟨C,hc,e⟩ := upper thin
  refine ⟨3*C*exp 2,by positivity,?_⟩
  filter_upwards [beta_le (show α < 1 by linarith)] with N h
  intro F _ _
  obtain ⟨hn,hj,hb⟩ := h
  have hp : 0 < logSize N := lt_of_lt_of_le zero_lt_one hj
  have hs : scale α (logSize N) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hj (by linarith)
  have ps : 0 < scale α (logSize N) := by unfold scale;positivity
  constructor
  · have hw : 0 < width α N := Nat.ceil_pos.mpr (by positivity)
    have fl := flatten_ac F 1 N (width α N) N hw
    rw [one_mul,br_one,← sq] at fl
    exact_mod_cast fl
  refine (e (F := F) α N hn hp hb).trans ?_
  calc
    _ ≤ C * (exp 2 * (N:ℝ)^2) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (price_upper ha hn hj) hc.le)
        (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem scale_log {α : ℝ} (ha : 1/2 < α) (hb : α < 1) {N : ℕ}
    (hj : 1 ≤ logSize N) :
    1 ≤ scale α (logSize N) ∧ scale α (logSize N) ≤ 2 * (log N)^(α-1/2) := by
  have hp : 0 ≤ log N := log_natCast_nonneg _
  have h : logSize N ≤ 2 * log N := by
    unfold logSize
    rw [div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [Clock.logtwo.1]
  have h₁ : (2:ℝ)^(α-1/2) ≤ 2 :=
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := rpow_one _
  have he := sub_nonneg.mpr ha.le
  refine ⟨one_le_rpow hj he,(rpow_le_rpow (by linarith) h he).trans ?_⟩
  rw [mul_rpow (by norm_num) hp]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem growing (thin : ThinBound.{u}) {α : ℝ} (ha : 1/2 < α) (hb : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {F : Type u} [Field F] [Infinite F],
      (br (mm F N (width α N) N):ℝ) ≤ C * price α N * (log N)^(α-1/2) := by
  obtain ⟨C,hc,e⟩ := upper thin
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [beta_le hb] with N h
  intro F _ _
  obtain ⟨hn,hj,hl⟩ := h
  obtain ⟨l,r⟩ := scale_log ha hb hj
  refine (e (F := F) α N hn (by linarith) hl).trans ?_
  rw [mul_assoc (6:ℝ),mul_assoc (6:ℝ),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold price;positivity)

end BorderRank.Tracking
