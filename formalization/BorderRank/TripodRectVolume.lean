import BorderRank.TripodRectShelf

/-! All positions of the grid share the same auxiliary wire and the same polynomial. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w U : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

theorem sharing (s : Contact K h) (cap : Fin n → Triple) {P Q : ℝ} {A : Size} {m : ℕ}
    (pp : 0 < P) (length : A 0+A 1+A 2 ≤ m)
    (ok : ∀ j, Stop.Yield s (cap j) 0 A ⟨0,0⟩ P)
    (price : ∀ j, Walk.cost h (Walk.roundCap (cap j)) ≤ Q * (P/2))
    (growY : Sharing.Spaced Q (fun i => (Walk.roundCap (cap i) 1:ℝ)^h.Y))
    (growZ : Sharing.Spaced Q (fun i => (Walk.roundCap (cap i) 2:ℝ)^h.Z)) :
    (n:ℝ)*P ≤ 4*m := by
  obtain ⟨U,T,pu,ht,shape,pay⟩ := Stop.common (fun _ => m) (fun _ => A) cap (fun _ => 0)
    (fun _ => length) ok
  have hz : Stop.rate h 0 = 0 := by norm_num [Stop.rate,Walk.price,Stop.legs]
  rw [hz,exp_zero,show P*1=P from mul_one _] at pay
  let D := Walk.cost h (Walk.dim U)
  have pd : 0 < D := Walk.cost_pos h (Walk.dim_pos pu)
  let B j := Stop.output (cap j) U
  have bd (j : Fin n) : (B j 0:ℝ)^h.X * (B j 1:ℝ)^h.Y * (B j 2:ℝ)^h.Z ≤ Q*(P*D/2) := by
    change Walk.cost h (fun i => Walk.dim U i * Walk.roundCap (cap j) i) ≤ _
    rw [Walk.cost_mul]
    linarith only [mul_le_mul_of_nonneg_left (price j) pd.le]
  have spaced {p : ℝ} (i : Leg)
      (gr : Sharing.Spaced Q (fun j => (Walk.roundCap (cap j) i:ℝ)^p)) :
      Sharing.Spaced Q (fun j => (B j i:ℝ)^p) := by
    intro j l e
    dsimp only [B,Stop.output]
    rw [Nat.cast_mul,Nat.cast_mul,mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity),mul_left_comm (16*Q)]
    exact mul_le_mul_of_nonneg_left (gr j l e) (by positivity)
  have hh := Sharing.equal s (batch m (Walk.wire K U)) T (fun _ => P*D/2)
    (fun i => (B i 0:ℝ)^h.X) (fun i => (B i 1:ℝ)^h.Y)
    (fun i => (B i 2:ℝ)^h.Z) Q ht pay (fun _ => by positivity)
    (fun i => by rw [shape,show Fintype.card (box (B i)).X = B i 0 from Fintype.card_fin _])
    (fun i => by rw [shape,show Fintype.card (box (B i)).Y = B i 1 from Fintype.card_fin _])
    (fun i => by rw [shape,show Fintype.card (box (B i)).Z = B i 2 from Fintype.card_fin _])
    bd (spaced 1 growY) (spaced 2 growZ)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s.copies,← Walk.wire_price s pu] at hh
  apply le_of_mul_le_mul_right _ pd
  unfold D at *
  linarith only [hh]

namespace Frame
variable (f : Frame g h L w B₀ C d)
include f

theorem volume (s : Contact K h) (li : ∀ j, s.Li j)
    (kpt : Saved L B₀ C d J M (fee K g w) S) (v : Stop.Histogram g (meshSlots M))
    (fill : Fill.{u} L U) (game : Policy B₀ C w U g) (hΛ : Λ = (8+w)*M+w*J)
    (hk : Funded C Λ (normalizer M d (fee K g w) S) 0 ⌈L⌉₊ M k) :
    √(M:ℝ)*exp (Λ-5) ≤ 4*(↑(3*each M k+1:ℕ):ℝ)*(sep (width L B₀ C)*d) := by
  let U := width L B₀ C
  let step := sep U*d
  have hs : 0 < step := mul_pos (by unfold sep U;linarith [f.width_ge]) (by linarith [f.scale])
  let N := ⌊√(M:ℝ)/step⌋₊+1
  let pos (j : Fin N) := j.val * step
  let cap j := goal h Λ (U*d) (pos j)
  have lo (j) : 0 ≤ pos j := by unfold pos;positivity
  have hi (j : Fin N) : pos j ≤ √(M:ℝ) :=
    (le_div_iff₀ hs).mp ((Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans
      (Nat.floor_le (by positivity)))
  have poscap (j) := f.goal_nonneg kpt hΛ (lo j) (hi j)
  have spaced {i : Leg} {p : ℝ} (hi : i ≠ 0) (hp : 0 < p) (hp' : p ≤ 2)
      (he : Walk.rho h i*p = h.A) :
      Sharing.Spaced (excess U) (fun j => (Walk.roundCap (cap j) i:ℝ)^p) := by
    intro j l e
    have eq : pos j = pos l + step := by unfold pos; rw [e,Nat.cast_succ];ring
    dsimp only [cap]
    rw [eq]
    exact f.grow hi hp hp' he (poscap l i)
  have len : v.lens k 0+v.lens k 1+v.lens k 2 ≤ 3*each M k + 1 := by
    have t := (v.profile k).2
    rw [Fin.sum_univ_three] at t
    rw [t,each,meshSlots]
    exact le_of_eq (by ring)
  have hx := sharing s cap (exp_pos (Λ-5)) len
    (fun j => f.family s li kpt v fill game hΛ hk 0 (lo j) (hi j))
    (fun j => f.price_limit (poscap j))
    (spaced (by decide) h.Ypos (by linarith [h.Xpos,h.Zpos,h.length_le]) h.uY)
    (spaced (by decide) h.Zpos (by linarith [h.Xpos,h.Ypos,h.length_le]) h.vZ)
  have hN : √(M:ℝ) ≤ N*step := by
    rw [← div_le_iff₀ hs]
    unfold N
    push_cast
    exact (Nat.lt_floor_add_one _).le
  apply (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hx hs.le

end Frame
end BorderRank.Tripod.Capped.Rect
