import BorderRank.TrackingDirection

/-! Separation of width tests and the ordering of stopping times. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape

variable {α x y t : ℝ}

theorem tangent_pow (ha : 0 ≤ α) (hb : α ≤ 1)
    (ht : 0 < t) (hx : t ≤ x) (hy : x ≤ y) :
    y^α - x^α ≤ α*(t^α/t)*(y-x) := by
  have px := ht.trans_le hx
  have py := px.trans_le hy
  have h : x^α / x ≤ t^α / t := by
    rw [← rpow_sub_one px.ne',← rpow_sub_one ht.ne']
    exact rpow_le_rpow_of_nonpos ht hx (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha)
    (sub_nonneg.mpr hy))
  have e (v u : ℝ) : exp u * (1 + (v-u)) ≤ exp v := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
    rw [← exp_add,add_sub_cancel] at a
    linarith
  let r := y/x
  have pr : 0 < r := by positivity
  have e₁ := mul_le_mul_of_nonneg_left (e (log r) (log r*α)) ha
  have e₂ := mul_le_mul_of_nonneg_left (e 0 (log r*α)) (sub_nonneg.mpr hb)
  rw [exp_log pr] at e₁
  rw [exp_zero] at e₂
  have b : r^α - 1 ≤ α*(r-1) := by
    rw [rpow_def_of_pos pr];linarith only [e₁,e₂]
  unfold r at b
  rw [div_rpow py.le px.le] at b
  have b' := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x^α)
  rw [sub_mul,div_mul_cancel₀ _ (by positivity : 0 < x^α).ne',one_mul] at b'
  refine b'.trans_eq ?_
  field_simp

def site (α j : ℝ) : Triple :=
  fun i => (if i=0 then j/2+j^α else j) * log 2

variable {γ K : ℝ} (p : 1/2 < γ) (q : γ ≤ 1)

theorem drift (ha : 0 ≤ α) (hb : α ≤ 1) (ht : 0 < t) (hx : t ≤ x) (hy : x ≤ y)
    (hk : 0 < K) (hγ : γ = beta α t)
    (hl : 1/(2*K) ≤ γ-1/2) (hu : γ-1/2 ≤ 1/K) :
    (1-α)*(y-x)/4 ≤ K*(offset (direction p q) (site α x)-offset (direction p q) (site α y)) ∧
    K*(offset (direction p q) (site α x)-offset (direction p q) (site α y)) ≤ y-x := by
  have px := ht.trans_le hx
  have dx := sub_nonneg.mpr hy
  have d := tangent_pow ha hb ht hx hy
  have e : γ-1/2 = t^α/t := by rw [hγ,beta];ring
  rw [← e] at d
  have g : 0 ≤ γ-1/2 := by linarith
  have a := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hl)
    (mul_nonneg (sub_nonneg.mpr hb) dx)
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp hu) dx
  have c := rpow_le_rpow px.le hy ha
  have w : K*(offset (direction p q) (site α x)-offset (direction p q) (site α y)) =
      K*((γ-1/2)*(y-x)-(y^α-x^α))*log 2 := by
    rw [(orientation p q _).2,(orientation p q _).2]
    norm_num [site]
    ring
  rw [w]
  have l : (1-α)*(y-x)/2 ≤ K*((γ-1/2)*(y-x)-(y^α-x^α)) := by
    linarith only [a,mul_le_mul_of_nonneg_left d hk.le]
  have u : K*((γ-1/2)*(y-x)-(y^α-x^α)) ≤ y-x := by
    linarith only [b,mul_le_mul_of_nonneg_left c hk.le]
  have l0 := mul_nonneg (sub_nonneg.mpr hb) dx
  constructor
  · linarith only [mul_le_mul l Clock.logtwo.1 (by norm_num) (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) Clock.logtwo.2).trans u

theorem time_drift (ha : 0 ≤ α) (hb : α ≤ 1) (ht : 0 < t) (hx : t ≤ x) (hy : x ≤ y)
    (hγ : γ = beta α t) :
    let P := prices (direction p q).z
    (y-x)/2 ≤ dot P (site α y) - dot P (site α x) ∧
    dot P (site α y) - dot P (site α x) ≤ 3*(y-x) := by
  have px := ht.trans_le hx
  have d := tangent_pow ha hb ht hx hy
  have e : γ-1/2 = t^α/t := by rw [hγ,beta];ring
  rw [← e] at d
  have c := rpow_le_rpow px.le hy ha
  have dx := sub_nonneg.mpr hy
  have d' : 0 ≤ (y-x)/2+(y^α-x^α) := by linarith
  have cl : (y-x)/2+(y^α-x^α) ≤ y-x := by
    have u : α*(γ-1/2) ≤ 1/2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right u dx,d]
  have s := (direction p q).price_nonneg 0
  rw [short_price] at s
  have pl : 0 < γ := by linarith
  have el : 1/(4*γ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have e₁ : 0 ≤ 1/(4*γ) := by positivity
  have e₂ : 0 ≤ 1/(4*γ^2) := by positivity
  let f := (1-1/(4*γ^2))*((y-x)/2+(y^α-x^α)) + (1/2+1/(4*γ))*(2*(y-x))
  have lo : y-x ≤ f := by
    unfold f
    linarith only [mul_nonneg s d',mul_nonneg e₁ dx]
  have hi : f ≤ 3*(y-x) := by
    unfold f
    linarith only [cl,mul_nonneg e₂ d',mul_le_mul_of_nonneg_right el dx]
  have w : dot (prices (direction p q).z) (site α y) - dot (prices (direction p q).z)
      (site α x) = f * log 2 := by
    rw [direction_price,direction_price]
    norm_num [f,site]
    ring
  dsimp only
  rw [w]
  constructor
  · linarith only [mul_le_mul lo Clock.logtwo.1 (by norm_num) (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) Clock.logtwo.2).trans hi

end BorderRank.Tracking
