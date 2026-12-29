import BorderRank.EdgeBound
import BorderRank.SteeringShapeComplete
import BorderRank.Rectangle

/-! Appendix F and Theorem 4.2, with the thin paper's Theorem 1.3
factored out to make the cross-project dependency explicit. -/
noncomputable section
namespace BorderRank
open Real Steering Steering.Edge Steering.Frame.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

def ThinBound : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c

theorem from_threshold {Q c : ℝ} (hc : 0 < c) (hq : 1 ≤ Q)
    (ht : ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c) :
    StepEstimate.{u} c := by
  obtain ⟨C,hC,e⟩ := complete.{u} hc hq
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨A,k₀,hA,b⟩ := e L hL
  refine ⟨A,k₀,hA,?_⟩
  intro F _ _ g hg n k hk hn x y z s
  obtain ⟨r,hr,h⟩ := b F (ht F) g hg n k hk hn (Edge.shape x y z) s
  exact (Nat.cast_le.mpr (br_le (ofThin_ranked h))).trans hr

theorem rect_log (thin : ThinBound.{u}) (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ x y z : ℝ, 0 ≤ z → z ≤ x → z ≤ y → x ≤ A*y → y ≤ A*x →
        let W := if x*y < z*(x+y) then curve x y z else x+y
        (shapeRank F x y z:ℝ) ≤ C * exp W * (1+√(W-(x+y))) := by
  let c := floorMass A
  have hc : 0 < c := by unfold c floorMass;positivity
  have cl : c ≤ 1 := (div_le_one (by positivity : 0 < 9*(2*A))).mpr (by linarith)
  obtain ⟨Q,hq,t⟩ := thin c hc cl
  obtain ⟨C,pc,u⟩ := curved ha (from_threshold hc hq t)
  let U := (⌈exp 0⌉₊:ℝ)^4
  have pu : 0 ≤ U := by positivity
  refine ⟨C+Q+U,by positivity,?_⟩
  intro F _ _ x y z hz zx zy xy yx
  dsimp only
  have hx : 0 ≤ x := hz.trans zx
  have hy : 0 ≤ y := hz.trans zy
  split
  next st =>
    have pz : 0 < z := hz.lt_of_ne (by intro e;rw [← e,zero_mul] at st;exact
      (not_lt_of_ge (mul_nonneg hx hy)) st)
    rw [← sub_sub]
    exact (u (F := F) x y z ⟨ha,pz,zx,zy,xy,yx,st.le⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith) (exp_pos _).le) (by positivity))
  next st =>
    rw [sub_self,sqrt_zero,add_zero,mul_one]
    by_cases e : x = 0
    · have ey : y = 0 := by rw [e,mul_zero] at yx;linarith
      apply (crude F e.le ey.le (zx.trans e.le)).trans
      rw [e,ey,add_zero,exp_zero,mul_one]
      unfold U at *
      rw [exp_zero] at pu ⊢
      linarith
    have px := hx.lt_of_ne (Ne.symm e)
    have py := hy.lt_of_ne (by intro h;rw [← h,mul_zero] at xy;linarith)
    have s : c^2*A ≤ 1 := by
      have h : c*A ≤ 1 := by unfold c floorMass;field_simp;linarith
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_of_le_one hc.le cl (by decide : 2 ≠ 0))
        (zero_le_one.trans ha)]
    obtain ⟨r,hr,d⟩ := t F x y z px py hz
      ((mul_le_mul_of_nonneg_left yx (sq_nonneg c)).trans
        (by rw [← mul_assoc];exact mul_le_of_le_one_left hx s))
      ((mul_le_mul_of_nonneg_left xy (sq_nonneg c)).trans
        (by rw [← mul_assoc];exact mul_le_of_le_one_left hy s))
      ((le_div_iff₀ (add_pos px py)).mpr (not_lt.mp st))
    exact (Nat.cast_le.mpr (br_le (ofThin_ranked d))).trans
      (hr.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))

theorem rect_upper (thin : ThinBound.{u}) (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Infinite F],
      ∀ a b c : ℕ, 0 < c → c ≤ a → c ≤ b → log a ≤ A*log b → log b ≤ A*log a →
        let P := exp (logPrice a b c)
        (br (mm F a b c):ℝ) ≤ C * P * (1+√(log (P/((a:ℝ)*b)))) := by
  obtain ⟨C,hc,e⟩ := rect_log thin A ha
  refine ⟨C,hc,?_⟩
  intro F _ _ a b c p zx zy xy yx
  have hx : 0 < (a:ℝ) := by exact_mod_cast p.trans_le zx
  have hy : 0 < (b:ℝ) := by exact_mod_cast p.trans_le zy
  have hz : 0 < (c:ℝ) := by positivity
  have u := e (F := F) (log a) (log b) (log c) (log_natCast_nonneg _)
    (log_le_log hz (Nat.cast_le.mpr zx)) (log_le_log hz (Nat.cast_le.mpr zy)) xy yx
  dsimp only
  rw [log_div (exp_pos _).ne' (mul_pos hx hy).ne',log_exp,log_mul hx.ne' hy.ne']
  simp only [shapeRank,exp_log hx,exp_log hy,exp_log hz,Nat.ceil_natCast] at u
  unfold logPrice
  split <;> rename_i h <;> simp [h,show curve (log c) (log a) (log b) =
      curve (log a) (log b) (log c) by unfold curve;ring] at * <;> exact u

end BorderRank
