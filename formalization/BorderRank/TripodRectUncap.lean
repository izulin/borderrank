import BorderRank.TripodRectDyadic

/-! The ceiling shift removes the one-copy restriction with uniform compact constants. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w : ℝ} {J M j r : ℕ}

def Upper (R C : ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K] {a b c : ℝ}, Sorted R a b c →
    ∀ j : ℕ, 1 ≤ j → H K a b c j 1 ≤ C*√(1+surplus a b c*j)

theorem upper_exists (hr : 1 ≤ R) : ∃ C, 0 < C ∧ Upper.{u} R C := by
  obtain ⟨C,hc,e⟩ := rect_log Frame.Shape.threshold.{u} (R^2) (one_le_pow₀ hr)
  refine ⟨2*C,by positivity,?_⟩
  intro F _ _ a b c p j hj
  let t := log 2*j
  have ht : 0 < t := mul_pos (by linarith [half_lower]) (by positivity)
  have hj' : t ≤ j := mul_le_of_le_one_left (by positivity) half_upper
  obtain ⟨pa,pb,pc⟩ := p.pos
  have q : 0 ≤ R := by linarith
  have x : a ≤ R^2*b := by linarith only [p.xa,mul_le_mul_of_nonneg_left p.bx q]
  have y : b ≤ R^2*a := by linarith only [p.xb,mul_le_mul_of_nonneg_left p.ax q]
  have ub := e (F:=F) (a*t) (b*t) (c*t) (by positivity)
    (mul_le_mul_of_nonneg_right p.left ht.le) (mul_le_mul_of_nonneg_right p.right ht.le)
    (by linarith only [mul_le_mul_of_nonneg_right x ht.le])
    (by linarith only [mul_le_mul_of_nonneg_right y ht.le])
  have st : a*t*(b*t) < c*t*(a*t+b*t) := by
    linarith only [mul_lt_mul_of_pos_right p.active (sq_pos_of_pos ht)]
  have eq : curve (a*t) (b*t) (c*t) = speed a b c*j := by
    rw [Exceptional.curve_scale pa pb pc ht,speed,mul_assoc]
  dsimp only at ub
  rw [ite_eq_left st,eq] at ub
  rw [H,atRank,br_one,Nat.cast_one,one_mul,div_le_iff₀ (exp_pos _)]
  apply ub.trans
  have he : speed a b c * j - (a*t+b*t) = surplus a b c*t := by
    rw [surplus,p.maxeq,speed,mul_assoc]; unfold t;ring
  rw [he]
  have h₁ : 1 ≤ √(1+surplus a b c*j) :=
    one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg p.positive.le (by positivity)))
  have h₂ : √(surplus a b c*t) ≤ √(1+surplus a b c*j) :=
    sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hj' p.positive.le).trans
      (le_add_of_nonneg_left zero_le_one))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ C*exp (speed a b c*j) by positivity)]

def intervalCost (R B₀ C : ℝ) := bound (span R) B₀ C * (27*R^2)

def uncapCost (R B₀ C D : ℝ) :=
  (1+3*R+span R+(D*√(1+4*(3*R)+2*span R)+1)^2) * (1+6*intervalCost R B₀ C)

theorem intervalCost_nn (R B₀ C : ℝ) : 0 ≤ intervalCost R B₀ C :=
  mul_nonneg (bound_nonneg _ _ _) (by positivity)

theorem uncapCost_pos (hr : 1 ≤ R) (B₀ C D : ℝ) : 0 < uncapCost R B₀ C D := by
  have h₁ := intervalCost_nn R B₀ C
  have h₂ : 0 < R := by linarith
  have h₃ : 0 < span R := h₂.trans_le (span_ge hr)
  unfold uncapCost
  positivity

theorem Sorted.gap_bound (p : Sorted R a b c) : surplus a b c ≤ 3*R := by
  rw [surplus,p.maxeq]
  linarith only [p.omega_hi,p.pos.1,p.pos.2.1]

theorem Sorted.uncap [Infinite K] (p : Sorted R a b c) (G : Geometry K)
    {U : ℝ} (fill : Fill.{u} (span R) U) (hb : 4 ≤ B₀) (hc : 1 ≤ C)
    (game : ∀ (w : ℝ) (g : Direction), 1 ≤ span R*w → w ≤ span R → 1 ≤ span R*g.c →
      Policy B₀ C w U g)
    (hd : 0 < D) (up : Upper.{u} R D) :
    ∃ E : ℕ → ℝ, (∀ j : ℕ, 1 ≤ j → IsGreatest
      {x | ∃ r : ℕ, 1 ≤ r ∧ x = reciprocal (surplus a b c) 1 (H K a b c) j r} (E j)) ∧
      ∀ J M : ℕ, 1 ≤ J →
      ∑ j ∈ Ico J (J+M), E j ≤ uncapCost R B₀ C D * ray (surplus a b c) 1 M := by
  obtain ⟨g,h,z⟩ := p.params
  have gm := game _ _ p.speed_low p.speed_high z.low
  have cap (J M : ℕ) (_ : 1 ≤ J) :
      (∑ j ∈ Ico J (J+M), 1/H K a b c j 1^2) ≤
        intervalCost R B₀ C * (1:ℝ)^2 * ray (surplus a b c) 1 M := by
    rw [one_pow,mul_one]
    exact z.interval G hb hc fill gm J M
  have hz (j r : ℕ) (_ : 1 ≤ j) (hr : 1 ≤ r) := z.h_ge G j hr
  have shift := shift_from_cost (a:=1) le_rfl p.speed_pos p.positive hd.le
    (fun j _ => le_refl (H K a b c j 1)) hz (up p) (dyadic_sub K a b c)
  obtain ⟨E,he,hs⟩ := uncap_all le_rfl p.speed_pos p.positive le_rfl
    (intervalCost_nn _ _ _) (le_refl (1:ℝ)) (fun j _ => zero_lt_one.trans_le (z.h_ge G j le_rfl))
    hz cap shift
  refine ⟨E,he,?_⟩
  intro J M hj
  apply (hs J M hj).trans
  have pr : 0 ≤ ray (surplus a b c) 1 M :=
    mul_nonneg (div_nonneg (sq_nonneg _) p.positive.le)
      (log_nonneg (le_add_of_nonneg_right (div_nonneg (mul_nonneg p.positive.le
        (by positivity)) (sq_nonneg _))))
  have hi : (speed a b c)⁻¹ ≤ span R := by rw [← one_div,div_le_iff₀ p.speed_pos];exact p.speed_low
  have hj' : 2 / speed a b c ≤ 2*span R := by rw [div_eq_mul_inv];linarith only [hi]
  rw [one_pow,mul_one]
  unfold uncapCost intervalCost
  have hh := p.gap_bound
  have hr : 0 ≤ R := by linarith [p.bound]
  have hc' := bound_nonneg (span R) B₀ C
  gcongr

end BorderRank.Tripod.Capped.Rect
