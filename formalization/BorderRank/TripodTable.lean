import BorderRank.TripodPlacement

/-! # Placed arrays and summation over registers

The three open sets of scalar ports are independent. A permutation
matching identifies each X coordinate with a Y and a Z coordinate.
A registered tensor is the ordinary sum of these matchings with an
extra basis vector on each arm at its tip.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {R : Type} {m l J : ℕ} {h : Arms}

abbrev Words (R : Type) (l : ℕ) := R → Fin (2^l)
abbrev Table (K : Type u) (R : Type) (l : ℕ) := Bundle K (fun _ : R => l)

def permute (l : ℕ) (p : Equiv.Perm R) : Equiv.Perm (Words R l) :=
  Equiv.arrowCongr p (Equiv.refl _)

variable [Fintype R] [DecidableEq R]

/-- A matching, with a fixed pure tensor at the tips. -/
def matchArray (K : Type u) [Field K] (l : ℕ) (p : Equiv.Perm R) {I : Format}
    (i : I.X) (j : I.Y) (k : I.Z) : Table K R l where
  I := I
  val x y z a b c := if y = permute l p x ∧ z = y then point i a*point j b*point k c else 0

def layer (K : Type u) [Field K] (l : ℕ) (p : Fin J → Equiv.Perm R)
    (w : Fin J × Fin J) : Table K R l :=
  matchArray K l ((p w.1).symm.trans (p w.2)) (I:=(unitTensor K J).shape) w.1 w.2 w.2

def panel (K : Type u) [Field K] (l : ℕ) (p : Fin J → Equiv.Perm R) : Table K R l where
  I := (unitTensor K J).shape
  val x y z i j k := if j=k then
    if y = permute l ((p i).symm.trans (p j)) x ∧ z = y then 1 else 0 else 0

def bare (K : Type u) [Field K] (l : ℕ) (p q : Equiv.Perm R) : Table K R l :=
  matchArray K l (p.symm.trans q) (I:=(unitTensor K 1).shape) 0 0 0

omit [DecidableEq R] in
theorem panel_sum (K : Type u) [Field K] (l : ℕ) (p : Fin J → Equiv.Perm R)
    (x y z : Words R l) (i j k : Fin J) :
    (panel K l p).val x y z i j k =
      ∑ w : Fin J × Fin J, (layer K l p w).val x y z i j k := by
  rw [Fintype.sum_prod_type]
  have e (a b : Fin J) :
      (layer K l p (a,b)).val x y z i j k =
        if i = a then (if j = b then (panel K l p).val x y z i j k else 0) else 0 := by
    by_cases ei : i=a
    · subst a
      by_cases ej : j=b
      · subst b
        simp [layer,matchArray,point,panel]
        split_ifs <;> grind
      · simp [layer,matchArray,point,ej]
    · simp [layer,matchArray,point,ei]
  simp [e]

/-- Regard all ports on each arm as co-located. -/
def fold (D : Table K R l) : Tensor K where
  shape := ⟨Words R l × D.I.X,Words R l × D.I.Y,Words R l × D.I.Z⟩
  val i j k := D.val i.1 j.1 k.1 i.2 j.2 k.2

omit [Fintype R] [DecidableEq R] in
theorem permute_match (l : ℕ) (u v : Equiv.Perm R) (x y : Words R l) :
    permute l u.symm x = permute l v.symm y ↔ y = permute l (u.symm.trans v) x := by
  change (fun i => x (u i)) = (fun i => y (v i)) ↔ y = (fun i => x (u (v.symm i)))
  constructor
  · intro e
    funext i
    simpa using (congrFun e (v.symm i)).symm
  · intro e
    subst y
    simp

theorem panel_restrict (K : Type u) [Field K] (l : ℕ) (p : Fin J → Equiv.Perm R) :
    batch (2^(l*Fintype.card R)) (mm K 1 1 J) ⊵ fold (panel K l p) := by
  let link : Words R l ≃ Fin (2^(l*Fintype.card R)) :=
    Fintype.equivFinOfCardEq (by simp [Words,← pow_mul])
  refine Deg.select
    (fun i => (link (permute l (p i.2).symm i.1),(0,0)))
    (fun j => (link (permute l (p j.2).symm j.1),(0,j.2)))
    (fun k => (link (permute l (p k.2).symm k.1),(0,k.2))) ?_
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
  change (unitTensor K (2^(l*Fintype.card R))).val (link (permute l (p i).symm x))
      (link (permute l (p j).symm y)) (link (permute l (p k).symm z)) *
      (mm K 1 1 J).val (0,0) (0,j) (0,k) = _
  change Fin J at i j k
  by_cases e : j=k
  · subst k
    simp [fold,panel,unitTensor,permute_match]
    grind
  · simp [fold,panel,unitTensor,e]

theorem panel_price (s : Contact K h) (l : ℕ) (p : Fin J → Equiv.Perm R) (hj : 0 < J) :
    logb 2 (max 1 (s.f (fold (panel K l p)))) ≤
      Fintype.card R * (l:ℝ) + (h.Y+h.Z)*logb 2 J := by
  have jp : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hy := h.Ypos
  have hz := h.Zpos
  have t : 1 ≤ (2:ℝ)^(l*Fintype.card R) * (J:ℝ)^(h.Y+h.Z) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_rpow jp (by positivity))
  have le := s.mono (panel_restrict K l p)
  rw [s.copies,s.yz,Nat.cast_pow,Nat.cast_ofNat] at le
  have a := (logb_le_logb (show (1:ℝ)<2 by norm_num) (lt_max_of_lt_left zero_lt_one)
    (lt_of_lt_of_le zero_lt_one t)).mpr (max_le t le)
  have h2 : logb 2 2 = 1 := by simpa only [bits_one] using logb_bits 1
  rw [logb_mul (by positivity) (by positivity),logb_pow,h2] at a
  have eq : logb 2 ((J:ℝ)^(h.Y+h.Z)) = (h.Y+h.Z)*logb 2 J := by
    unfold logb
    rw [log_rpow (by positivity)]
    ring
  rw [eq] at a
  push_cast at a
  linarith only [a]

end BorderRank.Tripod.Cycle
