import BorderRank.TripodPhaseStages

/-! Linearization in the two observable coordinates of a block of
halvings, with explicit control of the errors in the finite law. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath
set_option maxHeartbeats 900000
variable {as : List Move} {d : Triple} {h H ε : ℝ} {x : Position}

theorem all_imp {α : Type*} {μ : Law α} {P Q : α → Prop}
    (h : μ.All P) (f : ∀ x, P x → Q x) : μ.All Q := by
  induction μ with
  | pure x => exact f x h
  | split _ _ _ _ _ hl hr => exact ⟨hl h.1,hr h.2⟩

theorem expect_eq {α : Type*} {μ : Law α} {P : α → Prop} {f g : α → ℝ}
    (h : μ.All P) (he : ∀ x, P x → f x = g x) : μ.expect f = μ.expect g :=
  le_antisymm (Law.mono_on h (fun x hx => (he x hx).le)) (Law.mono_on h (fun x hx => (he x hx).ge))

theorem move_limit (as : List Move) (x : Position) :
    (Move.run as x).All (fun y => ‖y.gain-x.gain‖ ≤ 2*Move.duration as) := by
  induction as generalizing x with
  | nil => simp [Move.run,Law.All,Move.duration]
  | cons a as ih =>
    have hb (r : Bool) : (Move.run as (a.advance x r)).All
        (fun y => ‖y.gain-x.gain‖ ≤ 2*Move.duration (a::as)) := by
      apply all_imp (ih _)
      intro y hy
      rw [Move.duration]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (a.advance x r).gain _).trans
        ((add_le_add hy (a.advance_le x r)).trans (by linarith))
    exact ⟨hb false,hb true⟩

theorem p_le : ‖prices thirds‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; norm_num [prices,side,thirds])

theorem thirds_pos (i : Fin 3) : 0 < thirds i := by norm_num [thirds]

theorem p_bound (v : Triple) : |dot (prices thirds) v| ≤ 3*‖v‖ :=
  (dot_le _ _).trans (by linarith only [mul_le_mul_of_nonneg_right p_le (norm_nonneg v)])

theorem proj_bound (v : Triple) : ‖proj thirds v‖ ≤ 12*‖v‖ := by
  have h₁ := norm_simplex thirds_interior.1 thirds_interior.lo
  have h₂ : ‖fun i => (side thirds i)⁻¹‖ ≤ 3 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr (by intro i; norm_num [side,thirds])
  apply (proj_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold normProj
  apply (mul_le_of_le_one_left (by positivity) h₁).trans
  linarith [p_le]

def outChange (x y : Position) := Move.unit y.out - Move.unit x.out

theorem out_bound (x y : Position) : ‖outChange x y‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [Move.unit_le y.out,Move.unit_le x.out])

theorem stepShape_eq (x y : Position) :
    stepShape x y = proj thirds (y.gain-x.gain) + outChange x y := by
  rw [stepShape,coordinate,coordinate,outChange,proj_sub]
  abel

theorem stepShape_total (x y : Position) : total (stepShape x y) = 0 := by
  rw [stepShape,total_sub,total_coordinate thirds_pos thirds_total,
    total_coordinate thirds_pos thirds_total,sub_zero]

theorem step_bounds (ht : Move.duration as = h) (hh : h ≤ H) (hH : 1 ≤ H) (x : Position) :
    (Move.run as x).All (fun y => ‖stepShape x y‖ ≤ 26*H ∧ |stepPrice h x y| ≤ 7*H) := by
  apply all_imp (move_limit as x)
  intro y hy
  rw [ht] at hy
  constructor
  · rw [stepShape_eq]
    apply (norm_add_le _ _).trans
    linarith [proj_bound (y.gain-x.gain),out_bound x y]
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ h from (Move.duration_nonneg _).trans ht.le)]
    linarith [p_bound (y.gain-x.gain)]

def errorVector (h : ℝ) (d : Triple) (x : Position) (u : Tracked) :=
  u.pos.gain - x.gain - leading thirds d (Move.centered x u) h

def quadratic (h : ℝ) (d : Triple) (x : Position) (u : Tracked) :=
  Steering.gain d (h • d + Move.centered x u)

def correction (h : ℝ) (d : Triple) (x : Position) (u : Tracked) :=
  proj thirds (quadratic h d x u + errorVector h d x u)

theorem X_eq (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked} (hu : total u.M = 0) :
    stepShape x u.pos = (2*h) • d + u.M + correction h d x u := by
  have he : u.pos.gain - x.gain = leading thirds d (Move.centered x u) h + errorVector h d x u :=
    by rw [errorVector,add_sub_cancel]
  rw [stepShape_eq,he,proj_add,leading_proj thirds_pos thirds_total hd (Move.centered_total x u hu),
    correction,quadratic,proj_add,Move.centered,outChange]
  abel

theorem dot_gain_eq (hd : total d = 0) (v : Triple) :
    dot (prices thirds) (Steering.gain d v) = -(3/2)*dot d v := by
  norm_num [dot,prices,thirds,side,Steering.gain,Fin.reduceAdd]
  unfold total at hd
  linear_combination (3/2)*(v 0+v 1+v 2)*hd

theorem V_eq (hd : total d = 0) (h : ℝ) (x : Position) {u : Tracked} (hu : total u.M = 0) :
    stepPrice h x u.pos = -(3/2)*dot d (h • d + Move.centered x u) +
      dot (prices thirds) (errorVector h d x u) := by
  have he : u.pos.gain - x.gain = leading thirds d (Move.centered x u) h + errorVector h d x u :=
    by rw [errorVector,add_sub_cancel]
  rw [stepPrice,he,dot_add,leading_price thirds_pos thirds_total hd (Move.centered_total x u hu),
    ← gain_priceChange,dot_gain_eq hd]
  ring

theorem corr_le (hh : 0 ≤ h) (d : Triple) (x : Position) (u : Tracked) :
    ‖correction h d x u‖ ≤
      48*‖d‖*(h*‖d‖ + ‖u.M‖ + 2) + 12*‖errorVector h d x u‖ := by
  have h₁ : ‖Move.centered x u‖ ≤ ‖u.M‖ + 2 :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (out_bound x u.pos))
  have h₂ : ‖h • d + Move.centered x u‖ ≤ h*‖d‖+‖u.M‖+2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hh]
    linarith
  apply (proj_bound _).trans
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 12)).trans
  unfold quadratic
  linarith only [(gain_le d _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))]

theorem Block.error_budget (ha : Block as d h ε) (x : Position) :
    (Move.proxy as x).Budget (fun u => ‖errorVector h d x u‖) (2*ε) := by
  have hb := ha.reliable 0 ⟨x,0⟩
  have e (u : Tracked) : Move.offset (thirds+d) (0+Move.duration as) u -
      Move.offset (thirds+d) 0 ⟨x,0⟩ = errorVector h d x u := by
    rw [ha.time]
    funext i
    simp only [Move.offset,errorVector,leading,Steering.gain,Move.centered,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  simp only [e] at hb
  exact hb

theorem Block.error_mean (ha : Block as d h ε) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖errorVector h d x u‖) ≤ 1024*ε := by
  linarith only [(ha.error_budget x).1]

theorem Block.error_square (ha : Block as d h ε) (he : ε ≤ 1) (x : Position) :
    (Move.proxy as x).expect (fun u => ‖errorVector h d x u‖^2) ≤ 10^9*ε := by
  have h₀ := ha.nonneg
  have h₁ : exp (2*(2*ε)) ≤ 1 + 255*ε := by
    have hb := Law.exp_small (show 0 ≤ ε/2 by positivity) (by linarith)
    rw [show 2*(2*ε) = (8:ℕ)*(ε/2:ℝ) by norm_num;ring,exp_nat_mul]
    apply (pow_le_pow_left₀ (exp_pos _).le hb 8).trans
    have hn (n : ℕ) : ε^(n+1) ≤ ε :=
      pow_le_of_le_one h₀ he (by omega)
    linear_combination 28*(hn 1) + 56*(hn 2) + 70*(hn 3) + 56*(hn 4) + 28*(hn 5) + 8*(hn 6) + hn 7
  have h₂ (v : ℝ) (hv : 0 ≤ v) : v^2 ≤ 1024^2*(exp (v/512)-1) := by
    rw [show v/512 = v/1024+v/1024 by ring,exp_add,← sq]
    linarith only [pow_le_pow_left₀ (show 0 ≤ v/1024+1 by positivity) (add_one_le_exp _) 2,hv]
  apply le_trans ((Move.proxy as x).mono
    (fun u => h₂ ‖errorVector h d x u‖ (norm_nonneg _)))
  rw [Law.expect_mul,Law.expect_sub,Law.expect_const]
  linarith only [(ha.error_budget x).2,h₁,h₀]

end BorderRank.Tripod.Capped
