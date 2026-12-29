import BorderRank.ExceptionalPatch

/-! # Replacing each candidate price by the tangent price at the box -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering Filter
universe u
variable {K : Type u} [Field K] {h : Arms} {k j a : ℕ} {p q : ℝ × ℝ} {R L : ℝ}

def logs (p : ℝ × ℝ) (j : ℕ) : Triple := fun i => (j*log 2)*vec p i

theorem log_pos (hj : 0 < j) : 0 < (j:ℝ)*log 2 := mul_pos (by positivity) logtwo_pos

theorem Zone.logs_pos (f : Zone R p) (hj : 0 < j) : Pos (logs p j) :=
  fun i => mul_pos (log_pos hj) (f.vector i)

theorem Zone.mass_eq (f : Zone R p) (hj : 0 < j) : mass (logs p j) = mass (vec p) := by
  have ht := log_pos hj
  have hp := f.vector.total
  have e : totalPair (logs p j) = (j*log 2)^2 * totalPair (vec p) := by
    unfold totalPair logs;ring
  funext i
  rw [mass,mass,e,pairs,pairs]
  unfold logs
  field_simp

theorem Zone.price_eq (f : Zone R p) (hj : 0 < j) :
    W (logs p j) = j*log 2*curve 1 p.1 p.2 := by
  have h₁ : 0 < p.1 := f.vector 2
  have h₂ : 0 < p.2 := f.vector 0
  unfold W
  norm_num [logs,vec]
  have hu := curve_scale h₂ zero_lt_one h₁ (log_pos hj)
  rw [one_mul] at hu
  rw [mul_comm ((j:ℝ)*log 2) p.2,mul_comm ((j:ℝ)*log 2) p.1,hu]
  unfold curve;ring

theorem value_eq (K : Type u) [Field K] (p : ℝ × ℝ) (j : ℕ) :
    (br (product K (logs p j)):ℝ) = size K p (j*log 2) := by
  norm_num [product,Walk.wire,roundCap,logs,vec,size,mul_comm]

theorem Zone.lower (G : Geometry K) (f : Zone R p) (hj : 0 < j) : 1 ≤ cost K p j := by
  rw [cost,← f.price_eq hj,← value_eq K p j,one_le_div (exp_pos _)]
  apply price_le G (f.logs_pos hj)
  obtain ⟨g,e,_,h⟩ := f.shape
  intro i
  rw [f.mass_eq hj,← e]
  linarith [h.high i,h.pos]

theorem Zone.curve_bound (f : Zone R p) : curve 1 p.1 p.2 ≤ 3*R^6 := by
  have hp := f.pos
  have h₁ : 0 < p.1 := f.vector 2
  have h₂ : 0 < p.2 := f.vector 0
  have h₃ : 1/R ≤ p.1 := (f.bounds 2).1
  have h₄ : 1/R ≤ p.2 := (f.bounds 0).1
  have h₅ : (1/R)*(1/R) ≤ p.1*p.2 := mul_le_mul h₃ h₄ (by positivity) h₁.le
  field_simp at h₅
  have h₆ : 1*p.1+1*p.2+p.1*p.2 ≤ 3*R^2 := by
    have h₇ := le_self_pow₀ f.1 (show (2:ℕ) ≠ 0 by decide)
    linarith [f.2.2,mul_le_mul f.2.2.1 f.2.2.2 h₂.le hp.le]
  unfold curve
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) h₆ 2,
    mul_le_mul_of_nonneg_right h₅ (show 0 ≤ R^4 by positivity),pow_pos hp 4]

theorem scale_bounds (ha : a < blocks k) (hj : block k a j) :
    M k ≤ j ∧ (j:ℝ) ≤ 2*M k ∧ 0 < j := by
  have hp := M_pos k
  have ht := poly_pos k
  have hr := radius_pos k
  have h₀ : M k ≤ j := (le_add_of_nonneg_right (by positivity)).trans hj.1
  refine ⟨h₀,?_,by exact_mod_cast hp.trans_le h₀⟩
  have ht' : (a:ℝ)+1 ≤ poly k^4 := by unfold poly; exact_mod_cast Nat.succ_le_iff.mpr ha
  have eq : poly k^4*radius k^2 = M k := by
    rw [radius,div_pow,sq_sqrt hp.le];field_simp
  linarith only [hj.2,eq,mul_le_mul_of_nonneg_right ht' (sq_nonneg (radius k))]

theorem width_sq (k : ℕ) : width k^2*M k ≤ 1 := by
  have h := M_pos k
  have h' := poly_pos k
  rw [width,radius,div_pow,div_pow,sq_sqrt h.le]
  field_simp
  exact one_le_pow₀ (poly_ge _)

theorem width_small {R : ℝ} (_p : 0 < R) : ∀ᶠ k : ℕ in atTop, R*width k ≤ 1/8 := by
  have h : Tendsto M atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop ((8*R)^2))] with k hk
  have hp := M_pos k
  have hw := (width_bounds k).1
  have e := mul_le_mul_of_nonneg_left hk (sq_nonneg (width k))
  nlinarith only [width_sq k,e]

theorem neighbors (f : Zone R p) (hp : z h = mass (vec p))
    (g : Zone R q) (hq : dist q p ≤ width k) (ha : a < blocks k)
    (hj : block k a j) (he : R*width k ≤ 1/8) :
    W (logs q j) ≤ rate h (logs q j) + 5000*R^8 := by
  obtain ⟨_,hb,hj'⟩ := scale_bounds ha hj
  have hR := f.pos
  have hw := (width_bounds k).1
  have near : Near (vec q) (vec p) (R*width k) := by
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hq
    intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left (f.bounds i).1 (by positivity : 0 ≤ R*width k))
    rw [show R*width k*(1/R) = width k by field_simp]
    rcases leg_cases i with rfl|rfl|rfl
    · exact hq.2
    · simpa [vec] using hw.le
    exact hq.1
  have hclose (i) : |mass (logs q j) i-z h i| ≤ 12*(R*width k) := by
    rw [g.mass_eq hj',hp]
    exact mass_close f.vector near (by positivity) he i
  have hpre := tangent (g.logs_pos hj') h hclose
  have hW : W (logs q j) ≤ 6*M k*R^6 := by
    rw [g.price_eq hj']
    have e : j*(log 2) ≤ 2*M k := by
      linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
        (Nat.cast_nonneg (α:=ℝ) j)]
    apply le_trans _ (le_of_eq (show 2*M k * (3*R^6) = 6*M k*R^6 by ring))
    have h₁ : 0 < q.1 := g.vector 2
    have h₂ : 0 < q.2 := g.vector 0
    have h₃ := M_pos k
    exact mul_le_mul e g.curve_bound (by unfold curve;positivity) (by positivity)
  linarith only [hpre,mul_le_mul_of_nonneg_right hW (sq_nonneg (12*(R*width k))),
    mul_le_mul_of_nonneg_right (width_sq k) (pow_pos hR 8).le,pow_pos hR 8]

theorem cheap (K : Type u) [Field K] (f : Zone R p) (hp : z h = mass (vec p))
    (g : Zone R q) (hq : dist q p ≤ width k) (ha : a < blocks k)
    (hj : block k a j) (he : R*width k ≤ 1/8) (hl : 0 ≤ L)
    (u : cost K q j ≤ L) :
    (br (product K (logs q j)):ℝ) ≤ (L*exp (5000*R^8))*exp (rate h (logs q j)) := by
  rw [cost,← value_eq K q j,← g.price_eq (scale_bounds ha hj).2.2,
    div_le_iff₀ (exp_pos _)] at u
  have m := exp_le_exp.mpr (neighbors f hp g hq ha hj he)
  rw [exp_add] at m
  exact u.trans ((mul_le_mul_of_nonneg_left m hl).trans_eq (by ring))

end BorderRank.Exceptional.Stop
