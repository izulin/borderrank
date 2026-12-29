import BorderRank.TripodLinear

/-! The two first moments. The entering-output term is retained in
the price until separate blocks have been assembled. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath
set_option maxHeartbeats 1200000
variable {as : List Move} {d : Triple} {h H ε : ℝ} {x : Position}

def avg {α : Type*} (μ : Law α) (f : α → Triple) : Triple :=
  fun i => μ.expect (fun x => f x i)

section
variable {α : Type*} (μ : Law α) (f g : α → Triple)

theorem avg_sub : avg μ (fun x => f x - g x) = avg μ f - avg μ g := by
  funext i
  simp only [avg,Pi.sub_apply,Law.expect_sub]

theorem avg_add : avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  funext i
  simp only [avg,Pi.add_apply,Law.expect_add]

theorem avg_const (v : Triple) : avg μ (fun _ => v) = v := by
  funext i
  exact Law.expect_const _ _

theorem avg_dot (p : Triple) : μ.expect (fun x => dot p (f x)) = dot p (avg μ f) := by
  simp only [dot,Law.expect_add,Law.expect_mul,avg]

theorem avg_gain (d : Triple) :
    avg μ (fun x => Steering.gain d (f x)) = Steering.gain d (avg μ f) := by
  funext i
  simp only [avg,Steering.gain,Law.expect_mul,Law.expect_add]

theorem avg_proj (d : Triple) :
    avg μ (fun x => proj d (f x)) = proj d (avg μ f) := by
  funext i
  simp only [avg,proj,Law.expect_mul,Law.expect_add,Law.expect_sub,Law.expect_div,dot]

theorem avg_bound : ‖avg μ f‖ ≤ μ.expect (fun x => ‖f x‖) := by
  apply (pi_norm_le_iff_of_nonneg (μ.nonneg (fun x => norm_nonneg _))).mpr
  intro i
  exact (μ.abs_expect _).trans (μ.mono (fun x => coord_le (f x) i))

end

theorem avg_M (as : List Move) (x : Position) :
    avg (Move.proxy as x) Tracked.M = 0 := by
  funext i
  exact Move.mean_walk as ⟨x,0⟩ i

theorem proxy_center (as : List Move) (x : Position) :
    (Move.proxy as x).All (fun u => total u.M = 0) :=
  Move.walk_centered as ⟨x,0⟩ (by simp [total])

theorem proxy_expect (as : List Move) (x : Position) (f : Position → ℝ) :
    (Move.proxy as x).expect (fun u => f u.pos) = (Move.run as x).expect f :=
  Move.project as ⟨x,0⟩ f

theorem avg_centered (as : List Move) (x : Position) :
    avg (Move.proxy as x) (Move.centered x) =
    Move.unit x.out - avg (Move.run as x) (fun y => Move.unit y.out) := by
  unfold Move.centered
  rw [avg_sub,avg_M,avg_sub,avg_const]
  have he : avg (Move.proxy as x) (fun u => Move.unit u.pos.out) =
      avg (Move.run as x) (fun y => Move.unit y.out) := by
    funext i
    exact proxy_expect _ _ (fun y => Move.unit y.out i)
  rw [he]
  abel

theorem avg_centered_le (as : List Move) (x : Position) :
    ‖avg (Move.proxy as x) (Move.centered x)‖ ≤ 2 := by
  rw [avg_centered]
  apply (norm_sub_le _ _).trans
  have hb : ‖avg (Move.run as x) (fun y => Move.unit y.out)‖ ≤ 1 := by
    apply (avg_bound _ _).trans
    exact ((Move.run as x).mono (g := fun _ => 1) (fun y => Move.unit_le y.out)).trans
      (Law.expect_const _ _).le
  linarith [Move.unit_le x.out]

theorem Block.avg_error (ha : Block as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (errorVector h d x)‖ ≤ 1024*ε :=
  (avg_bound _ _).trans (ha.error_mean x)

theorem Block.avg_quadratic (ha : Block as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (quadratic h d x)‖ ≤ 4*‖d‖*(h*‖d‖+2) := by
  unfold quadratic
  rw [avg_gain,avg_add,avg_const]
  apply (gain_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_of_nonneg ha.time_nonneg]
  exact add_le_add le_rfl (avg_centered_le _ _)

theorem Block.mean (ha : Block as d h ε) (hd : total d = 0) (x : Position) :
    ‖avg (Move.run as x) (stepShape x) - (2*h) • d‖ ≤ 13000*(‖d‖+h*‖d‖^2+ε) := by
  have he : avg (Move.run as x) (stepShape x) =
      avg (Move.proxy as x) (fun u => (2*h) • d + u.M + correction h d x u) := by
    funext i
    unfold avg
    rw [← proxy_expect]
    exact expect_eq (proxy_center _ _) (fun u hu => congrFun (X_eq hd h x hu) i)
  rw [he,avg_add,avg_add,avg_const,avg_M,add_zero,add_sub_cancel_left]
  unfold correction
  rw [avg_proj,avg_add]
  apply (proj_bound _).trans
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 12)).trans
  linarith only [ha.avg_error x,ha.avg_quadratic x,ha.nonneg,
    norm_nonneg d,mul_nonneg ha.time_nonneg (sq_nonneg ‖d‖)]

/-- The uncorrected endpoint term, before combining two blocks. -/
def entrance (x : Position) := Move.unit x.out - thirds

theorem Block.output_center (ha : Block as d h ε) (x : Position) :
    ‖avg (Move.proxy as x) (Move.centered x) - (1-exp (-h)) • entrance x‖ ≤
      ‖d‖+42*ε := by
  rw [avg_centered]
  have h₀ := ha.nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖d‖+42*ε)).mpr
  intro i
  have he := ha.output i x
  unfold outDev at he
  rw [Law.expect_sub,Law.expect_const,Pi.add_apply] at he
  have hc := mul_le_mul_of_nonneg_left (coord_le d i)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha.time_nonneg)))
  have h₁ : |(1-exp (-h))*d i| ≤ ‖d‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha.time_nonneg)))]
    exact hc.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [exp_pos (-h)]))
  simp only [Real.norm_eq_abs,Pi.sub_apply,avg,Pi.smul_apply,smul_eq_mul,entrance]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp h₁]

theorem Block.price (ha : Block as d h ε) (hd : total d = 0) (hs : ‖d‖ ≤ 1)
    (x : Position) :
    |(Move.run as x).expect (stepPrice h x) + 3/2*h*dot d d +
      3/2*(1-exp (-h))*dot d (entrance x)| ≤ 4000*(‖d‖^2+ε) := by
  rw [← proxy_expect]
  have he := expect_eq (proxy_center as x)
    (f := fun u => stepPrice h x u.pos)
    (g := fun u => -(3/2)*dot d (h • d + Move.centered x u) +
      dot (prices thirds) (errorVector h d x u))
    (fun u hu => V_eq hd h x hu)
  rw [he,Law.expect_add,Law.expect_mul,avg_dot,avg_dot,avg_add,avg_const,dot_add,dot_smul]
  have hh := (dot_le d _).trans (mul_le_mul_of_nonneg_left (ha.output_center x) (by positivity))
  rw [dot_sub,dot_smul] at hh
  have hv := (p_bound _).trans (mul_le_mul_of_nonneg_left (ha.avg_error x) (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hv,ha.nonneg,
    sq_nonneg ‖d‖,mul_le_mul_of_nonneg_right hs ha.nonneg]

end BorderRank.Tripod.Capped
