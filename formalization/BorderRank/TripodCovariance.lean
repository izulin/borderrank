import BorderRank.TripodTrace

/-! The second moments in the observed shape coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath
set_option maxHeartbeats 1500000
variable {as : List Move} {d : Triple} {h H ε : ℝ}

def covError (H D ε : ℝ) := √H + H^2*D + H^2*ε

theorem covError_one {D : ℝ} (hH : 1 ≤ H) (hD : 0 ≤ D) (he : 0 ≤ ε) :
    1 + H*D ≤ covError H D ε := by
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ H^2*ε))
  exact add_le_add (one_le_sqrt.mpr hH) (mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by decide)) hD)

theorem covError_sq {D : ℝ} (hH : 1 ≤ H) (hD : 0 ≤ D) (hD' : D ≤ 1) (he : 0 ≤ ε) :
    H^2*D^2 + ε ≤ covError H D ε := by
  unfold covError
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (pow_le_of_le_one hD hD' (by decide)) (sq_nonneg H)).trans
      (le_add_of_nonneg_left (sqrt_nonneg _)))
    (le_mul_of_one_le_left he (one_le_pow₀ hH))

private theorem mixed_bound {α : Type*} {μ : Law α} {D : ℝ}
    (hH : 1 ≤ H) (hD : 0 ≤ D) (he : 0 ≤ ε)
    {f g : α → ℝ} (hf : μ.expect (fun x => f x^2) ≤ H)
    (hg : μ.expect (fun x => g x^2) ≤ 10^15*(H^2*D^2+ε)) :
    |μ.expect (fun x => f x * g x)| ≤ 10^16*covError H D ε := by
  let u := √H / (1 + √H*D)
  have hp : 0 < H := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hum : u*D ≤ 1 := by
    rw [show u*D = √H*D/(1 + √H*D) by unfold u; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h₁ : u ≤ √H := div_le_self (sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))
  have h₂ : √H ≤ H^2 := by
    apply le_trans _ (le_self_pow₀ hH (by decide) : H ≤ H^2)
    nlinarith only [sq_sqrt hp.le,one_le_sqrt.mpr hH]
  have huH : H/u = √H + H*D := by
    unfold u
    field_simp
    linarith only [sq_sqrt hp.le]
  apply (μ.product_budget hu f g).trans
  apply (add_le_add (div_le_div_of_nonneg_right hf hu.le) (mul_le_mul_of_nonneg_left hg hu.le)).trans
  rw [huH]
  unfold covError
  linarith only [mul_le_mul_of_nonneg_right hum (show 0 ≤ H^2*D by positivity),
    mul_le_mul_of_nonneg_right (h₁.trans h₂) he,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by decide) : H ≤ H^2) hD,sqrt_nonneg H,
    mul_nonneg (sq_nonneg H) hD,mul_nonneg (sq_nonneg H) he]

theorem Block.cross (ha : Block as d h ε) (hd : total d = 0) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) (i j : Fin 3) :
    |(Move.run as x).expect (fun y => stepShape x y i*stepShape x y j) -
      ((if i=j then 2/3 else 0)-2/9)*h| ≤ 10^17*covError H ‖d‖ ε := by
  let μ := Move.proxy as x
  let m := fun i (u : Tracked) => u.M i
  let e := fun i (u : Tracked) => stepShape x u.pos i - u.M i
  have hm (k : Fin 3) : μ.expect (fun u => m k u^2) ≤ H := by
    have hv := (Move.moment_walk as ⟨x,0⟩ k).1
    rw [ha.time] at hv
    simpa [μ,m,Move.proxy] using hv.trans (by simpa using hh : ((0:Triple) k)^2+h ≤ H)
  have he' (k : Fin 3) : μ.expect (fun u => e k u^2) ≤ 10^15*(H^2*‖d‖^2+ε) :=
    ha.shape_square hd he hs hH hh x k
  have h₁ (k l : Fin 3) := mixed_bound hH (norm_nonneg _) ha.nonneg (hm k) (he' l)
  have h₂ : |μ.expect (fun u => e i u * e j u)| ≤ 2*10^15*covError H ‖d‖ ε := by
    apply (μ.product_budget (by norm_num : (0:ℝ)<1) (e i) (e j)).trans
    linarith only [he' i,he' j,covError_sq hH (norm_nonneg d) hs ha.nonneg]
  have h₃ := ha.noise_cross he hs hH hh x i j
  have h₄ := covError_one hH (norm_nonneg d) ha.nonneg
  have h₅ : 0 ≤ covError H ‖d‖ ε := (by have := ha.nonneg; unfold covError; positivity)
  rw [← proxy_expect]
  have heq : (fun u : Tracked => stepShape x u.pos i*stepShape x u.pos j) =
      fun u => m i u*m j u + m i u*e j u + m j u*e i u + e i u*e j u := by
    funext u; unfold m e; ring
  rw [heq,Law.expect_add,Law.expect_add,Law.expect_add,abs_le]
  dsimp only [μ,m,e] at h₁ h₂ ⊢
  constructor <;> linarith only [abs_le.mp (h₁ i j),abs_le.mp (h₁ j i),abs_le.mp h₂,
    abs_le.mp h₃,h₄,h₅]

end BorderRank.Tripod.Capped
