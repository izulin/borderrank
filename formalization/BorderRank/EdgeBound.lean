import BorderRank.StrictUpper
import BorderRank.EdgePlan

/-! Combining the two exits. The threshold construction is needed only
for the variable exit, and for shapes below the threshold itself. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u
variable {x y z W s C A B D : ℝ}

def shapeRank (F : Type u) [Field F] (x y z : ℝ) :=
  br (mm F ⌈exp x⌉₊ ⌈exp y⌉₊ ⌈exp z⌉₊)

theorem crude (F : Type u) [Field F] {M : ℝ} (hx : x ≤ M) (hy : y ≤ M) (hz : z ≤ M) :
    (shapeRank F x y z:ℝ) ≤ (⌈exp M⌉₊:ℝ)^4 := by
  have d := (mm_crop F (Nat.ceil_mono (exp_le_exp.mpr hx))
    (Nat.ceil_mono (exp_le_exp.mpr hy)) (Nat.ceil_mono (exp_le_exp.mpr hz))).mono
  unfold shapeRank
  exact_mod_cast d.trans (square_crude _ _)

def StepEstimate (c : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L →
    ∃ A : ℝ, ∃ k₀ : ℕ, 0 ≤ A ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ (g : Direction), g.c = c → ∀ n k : ℕ, k₀ ≤ k → 2*Clock.R k ≤ n →
        ∀ x y z : ℝ, Frame.Shape.Split (shape x y z) g n k C L →
        (shapeRank F x y z:ℝ) ≤ A*(2:ℝ)^n

theorem compare {d : ℝ} (pw : 1 ≤ W) (ph : 0 ≤ d) (ps : 0 < s)
    (pD : 0 ≤ D) (hi : W/(4+d) < 2*s) :
    2*exp (W+D)*√((W+D)/s) ≤
      (2*exp D*√(8*(1+D))) * exp W*(1+√d) := by
  have t : W ≤ 2*s*(4+d) := ((div_lt_iff₀ (by positivity)).mp hi).le
  have e : (W+D)/s ≤ 8*(1+D)*(1+d) := by
    rw [div_le_iff₀ ps]
    have a : W+D ≤ W*(1+D) := by linarith only [mul_le_mul_of_nonneg_right pw pD]
    refine a.trans ?_
    linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 1+D),
      show 0 ≤ s*d*(1+D) by positivity]
  have u : √((W+D)/s) ≤ √(8*(1+D))*(1+√d) := by
    apply (sqrt_le_sqrt e).trans
    rw [sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_sqrt ph,sqrt_nonneg d]⟩
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*exp (W+D))).trans
  rw [exp_add]
  exact le_of_eq (by ring)

theorem choose_scale (a : ℕ) (h : 0 ≤ D) (hs : time a ≤ W/(4+D)) :
    ∃ k, a ≤ k ∧ time k*D ≤ W ∧ 4*time k ≤ W ∧ W/(4+D) < 2*time k := by
  obtain ⟨k,lo,hi,t⟩ := pick hs
  have e := (le_div_iff₀ (by positivity)).mp hi
  exact ⟨k,lo,by linarith [time_pos k],by linarith [mul_nonneg (time_pos k).le h],t⟩

theorem curved (ha : 1 ≤ A) (step : StepEstimate.{u} (floorMass A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ x y z : ℝ, Region A x y z →
        (shapeRank F x y z:ℝ) ≤ C * exp (curve x y z) * (1+√(curve x y z-x-y)) := by
  obtain ⟨C,hc,e⟩ := step
  obtain ⟨P,k₀,hp,t⟩ := e (allowance A C) (by unfold allowance; positivity)
  obtain ⟨k₁,lo,big⟩ := large_time (needed A C)
  let a := max k₀ k₁
  obtain ⟨H,M,hh,hm,f⟩ := strict_upper.{u} (2*A) (by linarith)
  let D := loss A (boost C)
  let U := (⌈exp M⌉₊:ℝ)^4
  let V := H*√(4*time a)
  let Z := P*(2*exp D*√(8*(1+D)))
  have pd : 0 ≤ D := by unfold D loss boost;positivity
  have pu : 0 ≤ U := by unfold U;positivity
  have pv : 0 ≤ V := by unfold V;positivity
  have pz : 0 ≤ Z := by unfold Z;positivity
  refine ⟨1+U+V+Z,by positivity,?_⟩
  intro F _ _ x y z r
  let W := curve x y z
  let d := W-x-y
  have p : 0 ≤ d := by unfold d W;linarith [r.flat]
  have w : 0 < W := r.pw
  by_cases h : M ≤ W
  · by_cases large : time a ≤ W/(4+d)
    · obtain ⟨k,lk,m,u,v⟩ := choose_scale a p large
      have l₁ := (le_max_right _ _).trans lk
      obtain ⟨g,n,eq,dn,rn,q⟩ := plan r (lo.trans l₁) (big k l₁).1 hc (big k l₁).2 m u
      apply (t (F := F) g eq n k ((le_max_left _ _).trans lk) dn x y z q).trans
      have j := rn.trans (compare (hm.trans h) p (time_pos k) pd v)
      refine (mul_le_mul_of_nonneg_left j hp).trans ?_
      change P * (_ * exp W * (1+√d)) ≤ _ * exp W * (1+√d)
      rw [← mul_assoc,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_left (by positivity)
    have e : W ≤ 4*time a*(1+√d)^2 := by
      have h' := (div_lt_iff₀ (by positivity)).mp (lt_of_not_ge large)
      have p' : 4+d ≤ 4*(1+√d)^2 := by nlinarith [sq_sqrt p,sqrt_nonneg d]
      linarith only [h',mul_le_mul_of_nonneg_left p' (time_pos a).le]
    have j := sqrt_le_sqrt e
    rw [sqrt_mul (by have := time_pos a; positivity),sqrt_sq (by positivity)] at j
    apply (f (F := F) x y z r.pos r.zx r.zy r.bounds.1 r.bounds.2.1 r.edge h).trans
    apply (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ H * exp W)).trans
    have h' : V ≤ 1+U+V+Z := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (exp_pos W).le) (by positivity : 0 ≤ 1+√d))
    exact le_of_eq (by unfold V;ring)
  have xw : x ≤ W := by unfold W;linarith [r.py,r.flat]
  have yw : y ≤ W := by unfold W;linarith [r.px,r.flat]
  have e := le_of_not_ge h
  apply (crude F (xw.trans e) (yw.trans e) (r.zx.trans (xw.trans e))).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _)))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr w.le))
  change U ≤ _
  linarith

end BorderRank.Steering.Edge
