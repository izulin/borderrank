import BorderRank.TripodRectHarmonic

/-! Theorem 4.3(i). Uniform two-sided estimates on the strict region, including all batches. -/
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

/-- E measures overhead against the ideal real exponent. F uses the exact price
of the integer shape. They have the same two-sided estimate with one constant. -/
structure TwoSided (K : Type u) [Field K] (a b c C D : ℝ) : Prop where
  positive : 0 < surplus a b c
  lower : ∀ j r : ℕ, 1 ≤ r → 1 ≤ H K a b c j r
  upper : ∀ j : ℕ, 1 ≤ j → H K a b c j 1 ≤ D*√(1+surplus a b c*j)
  peaks : ∃ E F : ℕ → ℝ, Peak (surplus a b c) (H K a b c) E ∧
    Peak (surplus a b c) (normalized K a b c) F ∧
    ∀ M : ℕ, ray (surplus a b c) 1 M ≤ C*∑ j ∈ Icc 1 M, E j ∧
      (∑ j ∈ Icc 1 M, E j) ≤ (∑ j ∈ Icc 1 M, F j) ∧
      (∑ j ∈ Icc 1 M, F j) ≤ C*ray (surplus a b c) 1 M

def jointConstant (R B₀ C D : ℝ) :=
  max ((1+3*R)*D^2) ((exp 3)^2 * uncapCost R B₀ C D)

theorem Sorted.both [Infinite K] (p : Sorted R a b c) (G : Geometry K)
    {U : ℝ} (fill : Fill.{u} (span R) U) (hb : 4 ≤ B₀) (hc : 1 ≤ C)
    (game : ∀ (w : ℝ) (g : Direction), 1 ≤ span R*w → w ≤ span R → 1 ≤ span R*g.c →
      Policy B₀ C w U g)
    (hd : 0 < D) (up : Upper.{u} R D) :
    TwoSided K a b c (jointConstant R B₀ C D) D := by
  obtain ⟨g,h,z⟩ := p.params
  obtain ⟨E,peak,cap⟩ := p.uncap G fill hb hc game hd up
  have he : Peak (surplus a b c) (H K a b c) E := peak
  refine ⟨p.positive,fun j _ hr => z.h_ge G j hr,up p, E,_,he,he.exact,?_⟩
  intro M
  have hn (j : ℕ) (hj : j ∈ Icc 1 M) : 0 ≤ E j :=
    le_trans (by positivity) (he.lower (mem_Icc.mp hj).1)
  have hp := p.positive
  refine ⟨?_,?_,?_⟩
  · apply (he.reverse hp (up p) (fun j _ => zero_lt_one.trans_le (z.h_ge G j le_rfl)) M).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg hn)
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right (by linarith only [p.gap_bound]) (sq_nonneg D))
  · refine sum_le_sum fun j hj => le_mul_of_one_le_left (hn j hj) ?_
    exact one_le_pow₀ (one_le_exp (sub_nonneg.mpr (p.rounding (mem_Icc.mp hj).1).1))
  · have hcap := cap 1 M le_rfl
    rw [Nat.add_comm, Ico_add_one_right_eq_Icc] at hcap
    have hnn : 0 ≤ ray (surplus a b c) 1 M := by
      unfold ray
      exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hcap (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hn j hj)
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
      (by linarith only [(p.rounding (mem_Icc.mp hj).1).2])) 2

theorem curve_turn (a b c : ℝ) : curve b c a = curve a b c := by
  unfold curve
  ring

theorem surplus_turn (a b c : ℝ) : surplus b c a = surplus a b c := by
  simp only [surplus,curve_turn a b c,max_comm,max_left_comm]

theorem price_turn (a b c : ℝ) : price b c a = price a b c := by
  simp only [price,curve_turn a b c,max_comm,max_left_comm,
    mul_comm,add_comm,and_assoc,and_left_comm,and_comm]

theorem TwoSided.turn (p : TwoSided K b c a C D) : TwoSided K a b c C D := by
  have hi : H K b c a = H K a b c := by
    funext j r
    rw [H,H,atRank,atRank,rotate_eq K r (sizeAt a j) (sizeAt b j) (sizeAt c j),
      speed,speed,curve_turn a b c]
  have hf : normalized K b c a = normalized K a b c := by
    funext j r
    rw [normalized,normalized,atRank,atRank,rotate_eq K r (sizeAt a j) (sizeAt b j) (sizeAt c j),
      rounded,rounded,price_turn (log (sizeAt a j)) (log (sizeAt b j)) (log (sizeAt c j))]
  constructor
  · exact (surplus_turn a b c) ▸ p.positive
  · rw [← hi];exact p.lower
  · rw [← hi,← surplus_turn a b c];exact p.upper
  · rw [← hi,← hf,← surplus_turn a b c];exact p.peaks

theorem moments (game : Policies) (R : ℝ) (hr : 1 ≤ R) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {K : Type u} [Field K] [Infinite K],
      Geometry K → ∀ {a b c : ℝ}, Boxed R a b c → TwoSided K a b c C D := by
  have hl := hr.trans (span_ge hr)
  obtain ⟨U,hU,fill⟩ := fill_bound.{u} (span R) hl
  obtain ⟨B₀,C,hb,hc,hgame⟩ := game _ _ hl hU
  obtain ⟨D,hd,up⟩ := upper_exists.{u} hr
  refine ⟨jointConstant R B₀ C D,D,?_,hd,?_⟩
  · exact lt_max_of_lt_right (mul_pos (by positivity) (uncapCost_pos hr _ _ _))
  intro F _ _ G a b c p
  have co {x y z : ℝ} (q : Sorted R x y z) := q.both G fill hb hc hgame hd up
  rcases le_total c a with h₁|h₁
  · rcases le_total c b with h₂|h₂
    · exact co ⟨p,h₁,h₂⟩
    · exact (co ⟨p.rotate.rotate,h₂,h₂.trans h₁⟩).turn.turn
  rcases le_total a b with h₂|h₂
  · exact (co ⟨p.rotate,h₂,h₁⟩).turn
  · exact (co ⟨p.rotate.rotate,h₂.trans h₁,h₂⟩).turn.turn

end BorderRank.Tripod.Capped.Rect
