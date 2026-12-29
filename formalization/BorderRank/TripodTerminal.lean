import BorderRank.TripodFinish

/-! At a successful stop the price controls the common part of the
three dimensions. The zero-sum coordinate controls their differences. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {B₀ C d B Λ α : ℝ} {J M k n : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}
  {x y : Position} {m : ℕ → ℕ}

theorem price_exact (x : Position) :
    Walk.price symmetric (logDim x) = depth x := by
  norm_num [Walk.price,logDim,symmetric,depth,dot,prices,thirds,side,Fin.reduceAdd]
  ring

theorem leg_exact (x : Position) (j : Leg) :
    logDim x j = 8/9*depth x + 2/3*(coordinate thirds x j - Move.unit x.out j + 1/3) := by
  fin_cases j <;>
    norm_num [logDim,depth,coordinate,proj,dot,prices,thirds,side,Fin.reduceAdd] <;> ring

theorem attach (i : ℕ) : 8/9 * (rate * i) = (i:ℝ)*log 4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,rate]
  push_cast
  ring

theorem room_for_stop (hb : 4 ≤ B₀) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hc' : charge B₀ C ≤ B) : 10 + C*d + reach B₀ d ≤ B*d := by
  have hp : 1 ≤ phaseK*B₀ := one_le_mul_of_one_le_of_one_le phaseK_ge (by linarith)
  have he : 1000*(phaseK*B₀)*C ≤ B := by unfold charge at hc'; linarith
  have h₁ : 10 + C + 100*phaseK*B₀ ≤ B := by
    linarith only [he,hp,hc,mul_le_mul_of_nonneg_left hc (show 0 ≤ phaseK*B₀ by linarith),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ C by linarith)]
  unfold reach
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ d by linarith),hd]

theorem stop_bounds (hb : 4 ≤ B₀) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hc' : charge B₀ C ≤ B) (hx : ‖offset α x‖ ≤ C*d)
    (hy : ‖stepShape x y‖ ≤ reach B₀ d)
    {i : ℕ} (price : depth y + rate*i ≤ Λ+2) (j : Leg) :
    logDim y j + (i:ℝ)*log 4 ≤ goal (Λ-5) (B*d) α j := by
  have h₁ : offset α y = stepShape x y + offset α x := by
    ext k; simp only [offset,stepShape,Pi.sub_apply,Pi.add_apply]; ring
  have h₂ : ‖offset α y‖ ≤ reach B₀ d + C*d := by
    rw [h₁]
    exact (norm_add_le _ _).trans (add_le_add hy hx)
  have h₃ := (abs_le.mp ((coord_le _ j).trans h₂)).2
  have h₄ : 0 ≤ Move.unit y.out j := by unfold Move.unit;split <;> norm_num
  unfold offset at h₃
  rw [leg_exact,← attach,goal]
  linarith only [price,h₃,h₄,room_for_stop hb hc hd hc',
    show 0 ≤ B*d from mul_nonneg (by linarith [charge_ge hb hc,show 4 ≤ B₀*C from
      (by linarith only [mul_le_mul hb hc zero_le_one (by linarith : 0 ≤ B₀)])]) (by linarith)]

theorem terminal_play (s : Kept B₀ C d J M H S) (hc' : charge B₀ C ≤ B)
    (hn : 2 ≤ n) (hn' : n ≤ M) (hl : duration n ≤ 2*B₀*d^2)
    {i : ℕ} (hi : i ∈ S) (hx : ‖offset α x‖ ≤ C*d)
    (ht : duration n ≤ Λ-rate*i-depth x) (ht' : Λ-rate*i-depth x ≤ duration n + 1)
    (ha : m i ≤ each M k) :
    Play J M m (goal (Λ-5) (B*d) α) (profile M (n+k)) x (exp (Λ-3)/2) := by
  obtain ⟨as,hready,hest⟩ := fixed_phase s.many hn hn' k
    (b:=0) (by simp [total]) (by simp)
  have ok (y : Position) (hy : ‖stepShape x y‖ ≤ reach B₀ d)
      (hp : |stepPrice (duration n) x y| ≤ 2) :
      Play J M m (goal (Λ-5) (B*d) α) (profile M k) y (exp (Λ-3)) := by
    have he : stepPrice (duration n) x y = depth y-depth x-duration n := by
      rw [stepPrice,dot_sub,depth,depth]
    rw [he] at hp
    have h₁ : depth y + rate*i ≤ Λ+2 := by linarith [abs_le.mp hp]
    have h₂ : exp (Λ-3) ≤ exp (Walk.price symmetric (logDim y) + rate*i) := by
      rw [price_exact,exp_le_exp]
      linarith [abs_le.mp hp]
    exact Play.weaken h₂ (Play.stop (s.sub hi) (fun j _ => ha.trans (each_le _ _ _))
      (stop_bounds s.base s.bound s.scale hc' hx hy h₁))
  obtain ⟨f,hf,hp⟩ := finish_half s.base s.scale (exp_pos _).le s.many hn hn' hl (hest x) ok
  have hgood : ∀ μ : Law Position,
      μ.All (fun y => Play J M m (goal (Λ-5) (B*d) α) (profile M k) y (f y)) := by
    intro μ
    induction μ with
    | pure y => exact hf y
    | split _ _ _ _ _ h₁ h₂ => exact ⟨h₁,h₂⟩
  exact Play.weaken hp (hready.play f (hgood _))

end BorderRank.Tripod.Capped
