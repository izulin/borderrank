import BorderRank.TripodRectEmergency

/-! Control of the quadratic slack without assuming the residual is strict. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

theorem fill_bound (L : ℝ) (hl : 1 ≤ L) :
    ∃ U : ℝ, 1 ≤ U ∧ Fill.{u} L U := by
  obtain ⟨C,hc,crude⟩ := coarse_bound.{u} (4*L^2) (by nlinarith only [hl,sq_nonneg (L-1)])
  let U := 15000000*L^4+C+600
  have hL := one_le_pow₀ hl (n:=4)
  have hU : 1 ≤ U := by unfold U;linarith
  have hu : 64*L^2 ≤ U := by
    unfold U
    linarith only [hL,hc,pow_le_pow_right₀ hl (show 2 ≤ 4 by decide)]
  refine ⟨U,hU,?_⟩
  intro F _ _ g h e hg cheap t r d v hr ht hd unit dn hv hv' y
  have ht' := (one_le_mul_of_one_le_of_one_le hU
    (le_add_of_nonneg_right hr : 1 ≤ 1+r)).trans ht
  have tp : 0 < t := by linarith
  let a := 8*L^2*(1+r)/t
  have pa : 0 ≤ a := by unfold a; positivity
  have ua : a ≤ 1/8 := by
    unfold a
    rw [div_le_iff₀ tp]
    linarith only [ht,mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+r by positivity)]
  have py : y = Stop.ray h t + Steering.gain g.z v := by
    unfold y
    have he : t • side g.z = Stop.ray h t := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul,e,Stop.ray,mul_comm]
    rw [he]
  have pr := Stop.ray_pos h tp
  have hray (i : Leg) : Stop.ray h t i = side g.z i*t := by rw [e]; rfl
  have near : Stop.Near y (Stop.ray h t) a := by
    intro i
    rw [py,Pi.add_apply,add_sub_cancel_left,hray]
    apply ((coord_le _ _).trans (gain_le _ _)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left g.small (by norm_num : (0:ℝ) ≤ 4))
      hv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4*1)).trans
    unfold a
    field_simp
    linarith only [hr,mul_le_mul_of_nonneg_right (side_low g hl hg i)
      (show 0 ≤ 1+r by positivity)]
  obtain ⟨pos,_,high⟩ := Stop.weight_compare pr near pa ua
  refine ⟨pos,?_⟩
  have bounded (i j : Leg) : y i ≤ 4*L^2*y j := by
    have low (k : Leg) := mul_le_mul_of_nonneg_right ua (pr k).le
    have h₁ : y i ≤ 2*t := by
      have ht₁ := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (g.side_le i)) tp.le
      linarith only [abs_le.mp (near i),low i,hray i,ht₁,tp]
    have h₂ : Stop.ray h t j ≤ 2*y j := by
      linarith only [abs_le.mp (near j),low j,pr j]
    rw [hray] at h₂
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg L),
      mul_le_mul_of_nonneg_right (side_low g hl hg j) tp.le]
  have err (i : Leg) : |Stop.mass y i-Walk.z h i| ≤ 12*a := by
    simpa only [Stop.ray_mass h tp] using Stop.mass_close pr near pa ua i
  have pay := Stop.tangent pos h err
  have hprice : Stop.rate h y = t := by
    unfold y
    rw [rate_add,ray_price e,gain_price e hv',add_zero]
  rw [hprice] at pay
  rw [Stop.ray_price h tp] at high
  have pd : 0 < d := by linarith
  have ge : 1 ≤ t/d^2 := (one_le_div (by positivity)).mpr dn
  let E := 1+log (t/d^2)+r^2/t
  have hE : 1+log (t/d^2) ≤ E := le_add_of_nonneg_right (by positivity)
  have hE' : 1+r^2/t ≤ E := by unfold E;linarith [log_nonneg ge]
  have hE₀ : 1 ≤ E := by linarith [log_nonneg ge]
  have budget : 5*(32*t)*(12*a)^2 ≤ 4000000*L^4*E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 4000000*L^4))
    unfold a
    field_simp
    linarith only [sq_nonneg (1-r),ht',sq_nonneg r]
  have pay' : Stop.W y ≤ t + 4000000*L^4*E :=
    pay.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ) ≤ 5)) (sq_nonneg _)).trans budget))
  have slack : Stop.W y-(y 1+y 2) ≤ 576*(t/d^2)+8000000*L^4*E := by
    have e₀ := err 0
    norm_num [Walk.z,Walk.rho] at e₀
    have h₁ : |1-2*Stop.mass y 0| ≤ 3*h.A + 24*a := by
      rw [abs_le] at e₀ ⊢
      constructor <;> linarith only [e₀,h.tpos,cheap]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    have eq : h.A = 1/d := (eq_div_iff pd.ne').mpr unit
    have h₃ : (1-2*Stop.mass y 0)^2 ≤ 18/d^2 + 8*(12*a)^2 := by
      rw [eq] at h₂
      rw [show (18:ℝ)/d^2 = 18*(1/d)^2 by ring]
      linarith only [h₂,sq_nonneg (3*(1/d)-24*a)]
    have h₄ := mul_le_mul high h₃ (sq_nonneg _) (by positivity)
    have dim := pos.log_dim 0
    change _ = y 1 + y 2 at dim
    rw [show 576*(t/d^2) = 32*t*(18/d^2) by ring]
    linarith only [dim,budget,h₄,mul_nonneg tp.le (sq_nonneg a)]
  have he : 1+√(Stop.W y-(y 1+y 2)) ≤ exp (578+8000000*L^4*E+log (t/d^2)) := by
    rw [exp_add,exp_log (by positivity)]
    have coeff : 0 ≤ 2+8000000*L^4*E := by
      have : 0 ≤ E := by linarith
      positivity
    have h₁ : 1+√(Stop.W y-(y 1+y 2)) ≤ (578+8000000*L^4*E)*(t/d^2) := by
      apply le_trans (add_le_add le_rfl (sqrt_le_sqrt slack))
      have p₀ : 0 ≤ E := by linarith
      have est (u : ℝ) (hu : 0 ≤ u) : √u ≤ 1+u := by
        rw [sqrt_le_iff]
        exact ⟨by positivity,by nlinarith [sq_nonneg u]⟩
      linarith only [est (576*(t/d^2)+8000000*L^4*E) (by positivity),
        le_mul_of_one_le_right coeff ge]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp (578+8000000*L^4*E)]) (by positivity))
  apply (crude (K:=F) y pos bounded).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (show C ≤ exp C by linarith [add_one_le_exp C]) (exp_pos _).le)
    he (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  change _ ≤ U*E + t
  unfold U
  linarith only [pay',hE,hE₀,mul_le_mul_of_nonneg_left hE₀ hc.le,
    mul_le_mul_of_nonneg_left hE₀ (show 0 ≤ L^4 by positivity),hL]

end BorderRank.Tripod.Capped.Rect
