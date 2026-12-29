import BorderRank.TripodPorts
import BorderRank.TripodCycle

/-! # Appendix A. Coordinate tensors with exposed scalar indices

A bundle is the coefficient array of a tensor with an extra label
argument for each arm. Closing
it identifies these arguments and sums the label. This lets us trace
the exact shifted tensor at the tips after every choice, including
after replication of a full sum retained at an earlier stage.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {R : Type} {d e : R → ℕ} {m l J : ℕ}

structure Bundle (K : Type u) {R : Type} (d : R → ℕ) where
  I : Format
  val : Labels d → Labels d → Labels d → Coeff K I

variable [Fintype R] [DecidableEq R]

def close (D : Bundle K d) : Tensor K :=
  ⟨D.I,fun i j k => ∑ x, D.val x x x i j k⟩

def replicate (D : Bundle K d) (C : Type) [Fintype C] :
    Bundle K (fun i : R × C => d i.1) where
  I := (many (close D) C).shape
  val x y z i j k := ∏ a : C, D.val (fun r => x (r,a)) (fun r => y (r,a)) (fun r => z (r,a)) (i a) (j a) (k a)

theorem close_replicate (D : Bundle K d) (C : Type) [Fintype C] [DecidableEq C] :
    close (replicate D C) = many (close D) C := by
  let e : Labels (fun i : R × C => d i.1) ≃ (C → Labels d) :=
    ⟨fun x a r => x (r,a),fun y i => y i.2 i.1,fun _ => rfl,fun _ => rfl⟩
  apply congrArg (Tensor.mk (many (close D) C).shape)
  funext i j k
  change (∑ x : Labels (fun i : R × C => d i.1),
      ∏ a : C, D.val (e x a) (e x a) (e x a) (i a) (j a) (k a)) =
    ∏ a : C, ∑ x, D.val x x x (i a) (j a) (k a)
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def single {L : ℕ} (X : Tensor K) {I : Format}
    (f : Maps K (batch (2^L) X).shape I) : Bundle K (fun _ : Unit => L) where
  I := I
  val x y z i j k := ∑ a, f.x i (x (),a) * ∑ b, f.y j (y (),b) *
    ∑ c, f.z k (z (),c) * X.val a b c

theorem close_single {L : ℕ} (X : Tensor K) {I : Format}
    (f : Maps K (batch (2^L) X).shape I) :
    close (single (L:=L) X f) = (batch (2^L) X).image f := by
  apply congrArg (Tensor.mk I)
  funext i j k
  let e : Labels (fun _ : Unit => L) ≃ Fin (2^L) := Equiv.funUnique _ _
  change (∑ x : Labels (fun _ : Unit => L), (single X f).val x x x i j k) = _
  rw [← Equiv.sum_comp e.symm]
  simp only [single,Maps.act,batch,Tensor.prod,unitTensor]
  simp [ite_mul,mul_ite,ite_and,e,Equiv.funUnique]
  change _ = ∑ x : Fin (2^L) × X.shape.X, f.x i x *
    ∑ y : Fin (2^L) × X.shape.Y, if x.1 = y.1 then f.y j y *
      ∑ z : Fin (2^L) × X.shape.Z, if y.1 = z.1 then f.z k z * X.val x.2 y.2 z.2 else 0 else 0
  simp [Fintype.sum_prod_type]

/-- The endpoints at positions 0,1 each receive one piece from every block. -/
abbrev Extra (m l : ℕ) := Fin (2^(m*l))
abbrev Packet (m l : ℕ) := Plain m l × Extra m l × Extra m l
abbrev Tape (m l : ℕ) := Pieces m → Fin (2^l)

def combine (m l : ℕ) : (Fin m → Fin (2^l)) ≃ Extra m l :=
  Fintype.equivFinOfCardEq (by simp [← pow_mul,Nat.mul_comm])

def packet (m l : ℕ) : Tape m l ≃ Packet m l where
  toFun v := (fun i => v (i.1,i.2.succ.succ),
    combine m l (fun a => v (a,0)), combine m l (fun a => v (a,1)))
  invFun z := fun i =>
    Fin.cons (α:=fun _ => Fin (2^l)) ((combine m l).symm z.2.1 i.1)
      (Fin.cons (α:=fun _ => Fin (2^l)) ((combine m l).symm z.2.2 i.1)
        (fun a => z.1 (i.1,a))) i.2
  left_inv v := by
    funext i
    obtain ⟨a,k⟩ := i
    refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun t => ?_) u) k <;> simp
  right_inv z := by
    obtain ⟨x,y,z⟩ := z
    simp only [Fin.cons_zero,Fin.cons_succ]
    change (x,combine m l ((combine m l).symm y),combine m l ((combine m l).symm z)) = _
    simp

def shuffle (l : ℕ) (p : Equiv.Perm (Pieces m)) : Tape m l ≃ Packet m l :=
  (Equiv.arrowCongr p (Equiv.refl _)).trans (packet m l)

/-- The three maps of a padded scalar formula. -/
abbrev Formula (K : Type u) [Field K] (m l : ℕ) (I : Format) :=
  Maps K (unitTensor K (2^(m*l))).shape I

def term {I : Format} (f : Formula K m l I) (x y : Extra m l) : Coeff K I :=
  fun i j k => f.x i x * f.y j y * f.z k y

theorem term_sum {I : Format} (f : Formula K m l I) (i j k) :
    ∑ x, term f x x i j k = f.act (unitTensor K (2^(m*l))).val i j k := by
  simp [term,Maps.act,unitTensor,mul_ite,mul_assoc,ite_and]

variable {slot : Copy m → R} {I H : Format}

def mixed (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p q : Equiv.Perm (Pieces m)) : Bundle K e where
  I := D.I.prod (I.prod H)
  val x y z i j k := ∑ v : Tape m l,
    let a := shuffle l p v
    let b := shuffle l q v
    D.val (pull.equiv (x,a.1)) (pull.equiv (y,b.1)) (pull.equiv (z,b.1)) i.1 j.1 k.1 *
      (term P a.2.1 b.2.1 i.2.1 j.2.1 k.2.1 * term M a.2.2 b.2.2 i.2.2 j.2.2 k.2.2)

def full (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p : Fin J → Equiv.Perm (Pieces m)) : Bundle K e where
  I := (unitTensor K J).shape.prod (D.I.prod (I.prod H))
  val x y z i j k := if j.1 = k.1 then (mixed D pull P M (p i.1) (p j.1)).val x y z i.2 j.2 k.2
    else 0

theorem close_full (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p : Fin J → Equiv.Perm (Pieces m)) :
    close (full D pull P M p) =
      register (fun i j => (close (mixed D pull P M (p i) (p j))).val) := by
  apply congrArg (Tensor.mk ((unitTensor K J).shape.prod (D.I.prod (I.prod H))))
  funext i j k
  simp only [close,full]
  split <;> simp

theorem close_matching (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p : Equiv.Perm (Pieces m)) :
    close (mixed D pull P M p p) = (close D).prod
      (((unitTensor K (2^(m*l))).image P).prod ((unitTensor K (2^(m*l))).image M)) := by
  apply congrArg (Tensor.mk (D.I.prod (I.prod H)))
  funext i j k
  let B (x : Labels e) (a : Packet m l) :=
    D.val (pull.equiv (x,a.1)) (pull.equiv (x,a.1)) (pull.equiv (x,a.1)) i.1 j.1 k.1 *
      (term P a.2.1 a.2.1 i.2.1 j.2.1 k.2.1 * term M a.2.2 a.2.2 i.2.2 j.2.2 k.2.2)
  change (∑ x, ∑ v, B x (shuffle l p v)) = _
  simp_rw [Equiv.sum_comp (shuffle l p)]
  simp only [Packet,Fintype.sum_prod_type,B,close,Tensor.image]
  rw [← Equiv.sum_comp pull.equiv,Fintype.sum_prod_type,← term_sum P,← term_sum M]
  simp only [← mul_sum,← sum_mul]

theorem increase {h : Arms} (s : Contact K h) (D : Bundle K d) (f : Aux s m l)
    (pull : Pull d e m l slot) (P : Formula K m l f.plus.shape)
    (M : Formula K m l f.minus.shape)
    (lp : P.act (unitTensor K (2^(m*l))).val = f.plus.val)
    (lm : M.act (unitTensor K (2^(m*l))).val = f.minus.val)
    (hj : (J:ℝ) = bits (m/2)) (hd : 0 < s.f (close D))
    (p : Fin J → Equiv.Perm (Pieces m)) :
    s.f (close D) * bits (2*m*(l:ℝ) + 0.4197*m) <
    s.f (close (full D pull P M p)) +
      offSum (fun i j => s.f (close (mixed D pull P M (p i) (p j)))) := by
  have diag (i : Fin J) :
      close (mixed D pull P M (p i) (p i)) = (close D).prod (f.plus.prod f.minus) := by
    rw [close_matching,Tensor.image,Tensor.image,lp,lm]
  rw [close_full]
  refine lt_of_lt_of_le ?_ (register_lower s _ _ diag)
  rw [s.mul,s.mul,hj]
  have lo := f.price
  have gt : bits (2*m*(l:ℝ) + 0.4197*m) < bits (m/2) * (s.f f.plus * s.f f.minus) := by
    rw [← bits_logb f.pp,← bits_logb f.pm,← bits_add,← bits_add]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    linarith only [lo]
  linarith only [mul_lt_mul_of_pos_left gt hd]

end BorderRank.Tripod.Cycle
