import BorderRank.TrackingSeed

/-! Convert a completed branch into enough residual products to
return its share of the common catalyst. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Steering.Run
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {H K j r m n t W : ℕ} {a w u z : Sizes} {o : Fin 3}
    {M : Tensor F}

theorem redeem (h : Ranked r (matrix F (z 1) (z 2) (z 0)))
    (pay : Deg M (copies m (copies n (matrix F (u 1) (u 2) (u 0)))))
    (fit : ∀ i, w i ≤ z i*u i) (j : ℕ) :
    Deg (copies j M) (copies (j*(m*n)/r) (matrix F (w 1) (w 2) (w 0))) := by
  apply (independently _ pay).trans
  apply (independently _ (fuse ..)).trans
  apply (fuse ..).trans
  apply (groups _ (Nat.div_mul_le_self _ r)).trans
  apply independently
  exact (h.keep _).trans ((Frame.Shape.join ..).trans
    (Frame.Shape.shrink _ (fit 1) (fit 2) (fit 0)))

theorem emit (F : Type u) [Field F] (o : Fin 3)
    (hh : 4 ≤ H) (hw : ∀ i, H^2 ≤ u i) (ha : ∀ i, i ≠ o → n ≤ a i)
    (h : Ranked r (matrix F (z 1) (z 2) (z 0)))
    (fit : ∀ i, H*w i ≤ z i*(u i*K)) :
    ∃ m : ℕ, H^6 ≤ 25^3*m ∧ ∀ j,
      Deg (copies j (station F a u o H K))
        (copies (j*(m*n)/r) (matrix F (w 1) (w 2) (w 0))) := by
  obtain ⟨t,v,b,c,d⟩ := finish F o K hh hw ha
  refine ⟨t,b,redeem h d ?_⟩
  intro i
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H)
  exact ((fit i).trans (Nat.mul_le_mul_left _ (c i))).trans_eq (by ring)

theorem renew (F : Type u) [Field F] (o p : Fin 3)
    (hh : 4 ≤ H) (hw : ∀ i, H^2 ≤ u i) (ha : ∀ i, i ≠ o → n ≤ a i)
    {b B P : ℕ} (hb : 0 < b) (hp : 0 < P)
    (fit : ∀ i, H*(w i*b) ≤ u i*K) (v : Sizes) (hs : size v ≤ B) :
    ∃ m : ℕ, H^6 ≤ 25^3*m ∧ ∀ j,
      Deg (copies j (station F a u o H K))
        (copies (j*(m*n)/(B*(216*P^6))) (station F v w p P (b*P))) := by
  obtain ⟨t,l,c,e,d⟩ := finish F o K hh hw ha
  refine ⟨t,c,fun j => ?_⟩
  apply (independently _ d).trans
  apply (independently _ (fuse ..)).trans
  apply (fuse ..).trans
  apply (groups _ (Nat.div_mul_le_self _ _)).trans
  apply independently
  have cov (i) : w i*b ≤ l i := Nat.le_of_mul_le_mul_left ((fit i).trans (e i)) (by omega)
  apply (independently _ (Frame.Shape.shrink F (cov 1) (cov 2) (cov 0))).trans
  apply (copy_le _ (Nat.mul_le_mul_right _ hs)).trans
  apply (groups _ le_rfl).trans
  apply Deg.prod (poly_rank F v p)
  apply (independently _ (deck_of_matrix ..)).trans
  let d := 6*P^2
  rw [show 216*P^6=1*d*d*d by unfold d;ring]
  exact (convert_deck (use (trade F hp hb (w 0)) (1*d*d))
    (use (trade F hp hb (w 1)) (1*d)) (use (trade F hp hb (w 2)) 1)).trans (single _)

end BorderRank.Steering.Run
