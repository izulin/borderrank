import BorderRank.TripodRectFinish

/-! The compensated terminal stop supplies the actual rounded matrix product. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def goal (h : Arms) (Λ D α : ℝ) : Triple := fun i =>
  dimRate h i * Λ + 2*Walk.rho h i*(α*axis i + D) + 4

theorem ceil_exp {r : ℝ} (hr : 0 ≤ r) : (⌈exp r⌉₊:ℝ) ≤ exp (r+1) := by
  rw [exp_add]
  linarith only [Nat.ceil_lt_add_one (exp_pos r).le,one_le_exp_iff.mpr hr,
    mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos r).le]

theorem rounded_dim (v : Triple) (pv : ∀ i, 0 ≤ v i) (j : Leg) :
    (Walk.dim (Walk.roundCap v) j:ℝ) ≤ exp (Stop.legs v j+2) := by
  have hd (i k : Leg) : (Walk.roundCap v i:ℝ) * Walk.roundCap v k ≤ exp (v i+v k+2) := by
    rw [show v i+v k+2 = v i+1+(v k+1) by ring,exp_add]
    exact mul_le_mul (ceil_exp (pv i)) (ceil_exp (pv k)) (by positivity) (exp_pos _).le
  rcases Walk.leg_cases j with rfl|rfl|rfl <;> norm_num [Walk.dim,Stop.legs] <;>
    exact hd _ _

namespace Frame
variable (f : Frame g h L w B₀ C d)
include f

theorem stop_bounds (hx : ‖offset g.z α x‖ ≤ C*d)
    (hy : ‖stepShape g.z x y‖ ≤ reach g B₀ d)
    (price : depth g.z y + w*i ≤ Λ+2) (j : Leg) :
    Stop.legs y.gain j + Stop.legs (rayAt g w i) j + 2 ≤
      goal h Λ (width L B₀ C*d) α j := by
  have h₁ : offset g.z α y = stepShape g.z x y + offset g.z α x := by
    unfold offset stepShape
    abel
  have h₂ : ‖offset g.z α y‖ ≤ reach g B₀ d + C*d := by
    rw [h₁]
    exact (norm_add_le _ _).trans (add_le_add hy hx)
  have h₃ := (abs_le.mp ((coord_le _ j).trans h₂)).2
  have h₄ : 0 ≤ Move.unit y.out j := by unfold Move.unit;split <;> norm_num
  have hd : 0 ≤ d := by linarith [f.scale]
  have h₅ : coordinate g.z y j + g.z j - Move.unit y.out j ≤ α*axis j + width L B₀ C*d := by
    simp only [offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,reach] at h₃
    unfold width
    linarith only [h₃,g.upper j,h₄,f.scale,mul_le_mul_of_nonneg_right f.max_le
      (mul_nonneg (by linarith [f.base] : 0 ≤ B₀) hd)]
  rw [leg_exact f.leg,rayAt,ray_legs f.leg,goal]
  linarith only [mul_le_mul_of_nonneg_left price (dimRate_pos h j).le,
    mul_le_mul_of_nonneg_left h₅ (Walk.rho_pos h j).le,dimRate_upper h j]

theorem at_stop (s : Contact K h) {A : Size}
    (ha : ∀ j, br (Stop.product K (rayAt g w i)) ≤ A j)
    (hx : ‖offset g.z α x‖ ≤ C*d)
    (hy : ‖stepShape g.z x y‖ ≤ reach g B₀ d)
    (price : depth g.z y + w*i ≤ Λ+2) (hp : Λ-3 ≤ depth g.z y + w*i) :
    Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 A y (exp (Λ-3)) := by
  let v := rayAt g w i
  let q := v + y.gain
  have pn (j : Leg) : 0 ≤ v j := by
    have h₁ := g.positive (j+1)
    have h₂ := g.positive (j+2)
    have h₃ := f.fast
    simp only [v,rayAt,Pi.smul_apply,smul_eq_mul,side]
    positivity
  have h₁ := Stop.terminal (s:=s) (m:=1) (x:=y) (q:=q) (a:=A) (r:=Walk.roundCap v)
    (c:=goal h Λ (width L B₀ C*d) α)
    (fun j _ => by rw [one_mul]; exact ha j)
    (fun j => by rw [show q-y.gain=v from add_sub_cancel_right _ _]; exact Nat.le_ceil _)
    (fun j => by
      rw [Nat.cast_one,one_mul]
      apply (mul_le_mul_of_nonneg_right (rounded_dim v pn j) (exp_pos _).le).trans
      rw [← exp_add]
      apply le_trans _ (Nat.le_ceil _)
      apply exp_le_exp.mpr
      linarith only [f.stop_bounds hx hy price j])
  obtain ⟨n,pn',ok⟩ := h₁
  refine ⟨n,pn',fun a b p p' r r' fit => le_trans ?_ (ok a b p p' r r' fit)⟩
  have hz : Stop.rate h 0 = 0 := by norm_num [Stop.rate,Walk.price,Stop.legs]
  have e := Stop.rate_sub h q y.gain
  rw [show q-y.gain=v from add_sub_cancel_right _ _,price_exact f.leg] at e
  unfold v rayAt at e
  rw [ray_price f.leg] at e
  rw [hz,exp_zero,mul_one,Nat.cast_one,one_mul,exp_le_exp]
  linarith

theorem terminal (s : Contact K h) (li : ∀ j, s.Li j)
    (kpt : Saved L B₀ C d J M H S) (v : Stop.Histogram g (meshSlots M))
    (hn : 2 ≤ n) (hn' : n ≤ M) (hl : duration n ≤ 2*B₀*d^2)
    (hx : ‖offset g.z α x‖ ≤ C*d)
    (ht : duration n ≤ Λ-w*i-depth g.z x) (ht' : Λ-w*i-depth g.z x ≤ duration n + 1)
    (ha : ∀ j, br (Stop.product K (rayAt g w i)) ≤ v.lens k j) :
    Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens (n+k)) x (exp (Λ-3)/2) := by
  obtain ⟨as,hready,hest⟩ := f.phase_at kpt v hn hn' k
    (b:=0) (by simp [total]) (by simpa using g.pos.le)
  have ok (y : Position) (hy : ‖stepShape g.z x y‖ ≤ reach g B₀ d)
      (hp : |stepPrice g.z (duration n) x y| ≤ 2) :
      Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens k) y (exp (Λ-3)) := by
    have he : stepPrice g.z (duration n) x y = depth g.z y-depth g.z x-duration n := by
      rw [stepPrice,dot_sub,depth,depth]
    rw [he] at hp
    exact f.at_stop s ha hx hy (by linarith [abs_le.mp hp]) (by linarith [abs_le.mp hp])
  obtain ⟨F,hF,hp⟩ := finish_half s (f.precise kpt) f.base f.scale (exp_pos _).le kpt.many
    hn hn' hl (hest x) ok
  have hgood : ∀ μ : Law Position,
      μ.All (fun y => Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens k) y (F y)) := by
    intro μ
    induction μ with
    | pure y => exact hF y
    | split _ _ _ _ _ h₁ h₂ => exact ⟨h₁,h₂⟩
  exact (Stop.run li hready F (hgood _)).weaken hp

end Frame
end BorderRank.Tripod.Capped.Rect
