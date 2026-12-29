import BorderRank.HeatMixture
import BorderRank.TripodRadial
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {I : Finset ℕ} {H T : ℕ → ℝ} {b r D ε h L c w : ℝ}

theorem Window.next {T₀ : ℝ} (z : Window s b T₀ r) (t : 2*b ≤ T₀) (m : Kick s L c w) : b ≤ T₀-w := by
  have h' := (m.time.left z.short).short
  rw [← div_eq_mul_inv,abs_le] at h'
  linarith only [(div_le_iff₀ z.tp).mp h'.2,t,z.tp]

theorem Pool.step (l : Pool s I H T b r D) (ht : ∀ i ∈ I, 2*b ≤ T i)
    (hl : s.p 740 ≤ h) (hu : h ≤ s.p 750) {μ : Law Position} {L c V F : Position → ℝ}
    (m : Moments s μ r (slopeSum I H T r/baseSum I H T r) h L c V)
    (hf : ∀ z, 0 ≤ F z)
    (stop : ∀ z, (∀ i ∈ I, b ≤ T i-(h+V z)) →
      score I H (fun i => T i-(h+V z)) b (r+(L z+c z)) (D*exp (-2*V z)) ≤ F z) :
    score I H T b r D ≤ μ.expect F := by
  let G₀ := baseSum I H T r
  have g₀ : G₀ ≠ 0 := l.gp.ne'
  let g (z : Position) := baseSum I H (fun i => T i-(h+V z)) (r+(L z+c z))
  let f (z : Position) := reserveSum I H (fun i => T i-(h+V z)) b (r+(L z+c z))
  have u := (l.params hl hu).advance m (g := fun z => g z/G₀) (e := fun z => f z/G₀)
    (fun _ m => l.models m) (F:=fun z => (5/4)*F z)
      (fun z => mul_nonneg (by norm_num) (hf z)) (by
        intro z hz
        have u := stop z (fun i hi => (l.band i hi).next (ht i hi) hz)
        change (1-(f z+D*exp (-2*V z))/g z)*(4/5) ≤ _ at u
        change 1-(f z/G₀+D/G₀*exp (-2*V z))/(g z/G₀) ≤ _
        rw [div_mul_eq_mul_div,← add_div,div_div_div_cancel_right₀ g₀]
        linarith only [u])
  rw [Law.expect_mul,Jet.mul,wide_val,← div_eq_inv_mul,← add_div] at u
  unfold score
  linarith only [u]

theorem offset_total (α : ℝ) (x : Position) : total (offset α x) = 0 := by
  have h := total_coordinate (z:=thirds) (fun _ => by norm_num [thirds]) thirds_total x
  simp [offset,total]
  unfold total at h
  linarith only [h]

theorem offset_next (α : ℝ) (x z : Position) :
    radius (offset α x)+(linear (offset α x) (stepShape x z)+radius (stepShape x z)) =
      radius (offset α z) := by
  have a : offset α z = offset α x + stepShape x z := by
    funext i
    simp only [offset,stepShape,Pi.add_apply,Pi.sub_apply]
    ring
  rw [a]
  simp only [radius,linear,dot,Pi.add_apply]
  ring

theorem remain_step (Λ : ℝ) (x z : Position) (i : ℕ) (h : ℝ) :
    remaining Λ x i-(h+stepPrice h x z) = remaining Λ z i := by
  simp only [remaining,stepPrice,depth,dot,Pi.sub_apply]
  ring

theorem localStep : LocalStep := by
  intro s b Λ α D h ε x I H y r T hd hi ha hb ht hl hu hε he hp
  have l : Pool s I H T b r D := ⟨hi,ha,hb,hd,hp⟩
  let k := slopeSum I H T r/baseSum I H T r
  have hs : s.O (-6300) k := B.of_pos l.slopePos l.slopeHigh
  obtain ⟨i,hi'⟩ := hi
  have hr := (le_abs_self _).trans (hb i hi').rsmall.abs
  have hy : total y = 0 := offset_total _ _
  refine ⟨(-k/2) • y,?_,?_,?_⟩
  · simp [total,Pi.smul_apply,smul_eq_mul]
    unfold total at hy
    linear_combination (-k/2)*hy
  · apply (RingEst.control_norm hr l.slopePos l.slopeHigh).trans
    exact (s.tiny (by decide)).trans (by norm_num)
  intro μ m F hF hstop
  have e := radial s y k h ε x μ hy hr l.slopePos hs hl hu hε (l.slopeLow he) m
  apply l.step ht hl hu e hF
  intro z hz
  dsimp only [T,r,y] at hz ⊢
  simp only [remain_step,offset_next] at hz ⊢
  exact hstop z hz
end BorderRank.Tripod.Capped.Heat
