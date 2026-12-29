import BorderRank.TrackingDispatch
import BorderRank.TrackingDrift

/-! Prices along a moving window. The score uses the unrounded log
sides and is at most one by the spectral bound on every batch. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape Tripod Tripod.Sharing
open scoped Classical
universe u
variable {γ α β : ℝ} {j b : ℕ} {F : Type u} [Field F]
    (p : 1/2 < γ) (q : γ ≤ 1)

def plain (F : Type u) [Field F] (α : ℝ) (g : Direction) (j b : ℕ) :=
  ((b:ℝ) / br (batch b (input F α j))) * exp (dot (prices g.z) (site α j))

theorem symmetric_quote {x : Triple} {a c : ℕ}
    (s : Contact F (widthArms p)) (pa : 0 < a) (pc : 0 < c)
    (u : x 0 ≤ log c) (v : x 1 ≤ log a) (w : x 2 ≤ log a) :
    exp (dot (prices (direction p q).z) x) ≤ s.f (mm F a a c) := by
  rw [← log_le_log_iff (exp_pos _) (s.mm_pos pa pa pc),log_exp,
    contact_formula s pa pa pc,direction_price,← (width_rates p).2.1]
  have h := (widthArms p).Xpos
  have g := (widthArms p).Ypos
  have r := (widthArms p).Zpos
  have a' : 1/2 + 1/(4*γ) = (2*(widthArms p).X + (widthArms p).Y + (widthArms p).Z)/2 := by
    rw [(width_rates p).1];ring
  rw [a']
  linarith only [mul_le_mul_of_nonneg_left u g.le,mul_le_mul_of_nonneg_left u r.le,
    mul_le_mul_of_nonneg_left v h.le,mul_le_mul_of_nonneg_left v g.le,
    mul_le_mul_of_nonneg_left v r.le,mul_le_mul_of_nonneg_left w h.le,
    mul_le_mul_of_nonneg_left w g.le,mul_le_mul_of_nonneg_left w r.le]

theorem site_dims (α : ℝ) (hj : 1 ≤ j) :
    exp (site α j 0) ≤ width α (2^j) ∧ exp (site α j 1) = ↑(2^j:ℕ) ∧
      exp (site α j 2) = ↑(2^j:ℕ) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have e : exp (site α j 0) = (↑(2^j:ℕ):ℝ)^beta α j := by
    rw [rpow_def_of_pos (by positivity)]
    push_cast
    rw [log_pow]
    norm_num [site,beta]
    field_simp
  rw [width,dyadic,e]
  have a : exp ((j:ℝ)*log 2) = ↑(2^j:ℕ) := by
    rw [exp_nat_mul,exp_log (by norm_num)];push_cast;rfl
  exact ⟨Nat.le_ceil _,a,a⟩

theorem plain_bounded (s : Contact F (widthArms p)) (hj : 1 ≤ j) (hb : 1 ≤ b) :
    plain F α (direction p q) j b ∈ Set.Icc (0:ℝ) 1 := by
  have x := site_dims α hj
  have pc : 0 < width α (2^j) := Nat.ceil_pos.mpr (by positivity)
  have pa : 0 < (2:ℕ)^j := by positivity
  have z : exp (dot (prices (direction p q).z) (site α j)) ≤ s.f (input F α j) :=
    symmetric_quote p q s pa pc
      ((le_log_iff_exp_le (by positivity)).mpr x.1)
      ((le_log_iff_exp_le (by positivity)).mpr x.2.1.le)
      ((le_log_iff_exp_le (by positivity)).mpr x.2.2.le)
  have c := s.le_br (batch b (input F α j))
  rw [s.copies] at c
  have h : 0 < (br (batch b (input F α j)):ℝ) := by
    rw [input_cost];exact cost_pos _ _ _ hb
  refine ⟨by unfold plain;positivity,?_⟩
  rw [plain,div_mul_eq_mul_div,div_le_one h]
  exact (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans c

include p in
theorem unrounded {x : ℝ} (hx : 0 < x) (hb : 1/2 ≤ β)
    (near : |β-γ| ≤ 1/√x) :
    x*omega β ≤ 2 + ((1-1/(4*γ^2)) * (β*x)+(1/2+1/(4*γ))*(x+x)) := by
  have pp : 0 < β := by linarith
  have e : omega β = (1+2*β)^2/(4*β) := by rw [omega];field_simp;ring
  rw [e]
  have pg : 0 < γ := by linarith
  rw [show (1/2+1/(4*γ))*(x+x) = (1+1/(2*γ))*x by field_simp;ring]
  linarith only [close_sq hx near,mul_le_mul_of_nonneg_right (tangent p hb) hx.le]

theorem plain_compares (F : Type u) [Field F] {M J j b : ℕ}
    (w : Block α M) (lo : M ≤ J) (hi : J ≤ 2*M) (hl : J ≤ j)
    (hu : j < J+span α M) (eq : γ = beta α J) :
    ratio F α j b ≤ exp 2 * plain F α (direction p q) j b := by
  have hj := w.large.trans (lo.trans hl)
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have h : 0 < log ((2:ℝ)^j) := by rw [log_pow];exact mul_pos pj (log_pos (by norm_num))
  have u := unrounded p h (beta_gt α pj).le (by rw [eq];exact w.near lo hi hl hu)
  have e : price α (2^j) ≤ exp 2 * exp (dot (prices (direction p q).z) (site α j)) := by
    rw [price,dyadic,rpow_def_of_pos (by positivity),← exp_add,exp_le_exp,direction_price]
    push_cast
    rw [log_pow] at u ⊢
    rw [show beta α j*((j:ℝ)*log 2) = ((j:ℝ)/2+(j:ℝ)^α)*log 2 by
      rw [beta];field_simp] at u
    exact u
  rw [ratio,plain,input_cost]
  simpa only [mul_assoc,mul_left_comm,mul_comm,div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left e (show 0 ≤ (b:ℝ)/cost F α (2^j) b by unfold cost;positivity)

end BorderRank.Tracking
