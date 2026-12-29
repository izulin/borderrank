import BorderRank.TripodMean
import BorderRank.Orient
import BorderBinary

/-! # Appendix B. Wire and convolution coordinates in the two-block split. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Walk
open ThinMatmul.Border (pair pt Tri root convolution)
open Polynomial
universe u
variable {K : Type u} [Field K]

/-- Lift a triangular split through auxiliary wires. -/
def triProd {A B D : ThinMatmul.Border.Tensor K} (t : Tri A B D)
    (W : ThinMatmul.Border.Tensor K) : Tri (A.prod W) (B.prod W) (D.prod W) where
  low := ⟨fun x => pair (t.low.x x.1) (pt x.2),
          fun y => pair (t.low.y y.1) (pt y.2),
          fun z => pair (t.low.z z.1) (pt z.2)⟩
  high := ⟨fun x => pair (t.high.x x.1) (pt x.2),
           fun y => pair (t.high.y y.1) (pt y.2),
           fun z => pair (t.high.z z.1) (pt z.2)⟩
  left := by
    intro x y z
    dsimp only
    rw [ThinMatmul.Border.Tensor.prod_form,t.left,ThinMatmul.Border.Tensor.at_pt]
    simp [ThinMatmul.Border.Tensor.prod]
  right := by
    intro x y z
    dsimp only
    rw [ThinMatmul.Border.Tensor.prod_form,t.right,ThinMatmul.Border.Tensor.at_pt]
    simp [ThinMatmul.Border.Tensor.prod]
  zero := by
    classical
    intro f y z
    dsimp only
    unfold ThinMatmul.Border.Tensor.form ThinMatmul.Border.Tensor.prod
    simp only [Fintype.sum_prod_type,pair,pt,map_mul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    have a := t.zero (fun j => if j = i then f (j,k) else 0) y.1 z.1
    simp [ThinMatmul.Border.Tensor.form,ite_mul,mul_ite] at a
    simp [ite_mul,mul_ite]
    rw [← zero_mul (C (W.val k y.2 z.2)),← a,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

def thinWire (K : Type u) [Field K] (a b c : ℕ) : ThinMatmul.Border.Tensor K where
  L := Fin a × Fin b
  M := Fin b × Fin c
  R := Fin a × Fin c
  val x y z := if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

abbrev conv (K : Type u) [Field K] (a b : ℕ) := ofThin (convolution K a b)

/-- Equivalence under reindexing, recorded in the two directions of degeneration. -/
structure Same (A B : Tensor K) : Prop where
  toDeg : A ⊵ B
  fromDeg : B ⊵ A

namespace Same
variable {A B D E : Tensor K}
@[refl] theorem refl (A : Tensor K) : Same A A := ⟨.refl _,.refl _⟩
theorem trans (x : Same A B) (y : Same B D) : Same A D :=
  ⟨x.toDeg.trans y.toDeg,y.fromDeg.trans x.fromDeg⟩
theorem symm (x : Same A B) : Same B A := ⟨x.fromDeg,x.toDeg⟩
theorem prod (x : Same A B) (y : Same D E) : Same (A.prod D) (B.prod E) :=
  ⟨x.toDeg.prod y.toDeg,x.fromDeg.prod y.fromDeg⟩
theorem xy (x : Same A B) : Same A.xy B.xy := ⟨x.toDeg.xy,x.fromDeg.xy⟩
theorem yz (x : Same A B) : Same A.yz B.yz := ⟨x.toDeg.yz,x.fromDeg.yz⟩
theorem phi {h : Arms} (s : Contact K h) (x : Same A B) (b : Size) :
    normalizedPhi s A b = normalizedPhi s B b :=
  le_antisymm (phi_mono s x.fromDeg b) (phi_mono s x.toDeg b)
end Same

variable (K : Type u) [Field K]

theorem conv_xy (a b : ℕ) : Same (conv K a b).xy (conv K b a) := by
  constructor
  · refine Deg.select id id (Fin.cast (show b+a-1=a+b-1 by omega)) ?_
    intro x y z
    simp [conv,Tensor.xy,ofThin,convolution,Nat.add_comm]
  · refine Deg.select id id (Fin.cast (show a+b-1=b+a-1 by omega)) ?_
    intro x y z
    simp [conv,Tensor.xy,ofThin,convolution,Nat.add_comm]
    rfl

theorem mm_xy (a b c : ℕ) : Same (mm K a b c).xy (mm K c b a) := by
  constructor <;> refine Deg.select Prod.swap Prod.swap Prod.swap ?_ <;>
    intro x y z <;> simp [Tensor.xy,mm] <;> split_ifs <;> grind

theorem mm_yz (a b c : ℕ) : Same (mm K a b c).yz (mm K b a c) := by
  constructor <;> refine Deg.select Prod.swap id id ?_ <;>
    intro x y z <;> simp [Tensor.yz,mm] <;> split_ifs <;> grind

theorem root_prod (p a b e f g : ℕ) : Same
    (ofThin ((root K p a b).prod (thinWire K e f g)))
    ((conv K (a+1) b).prod (mm K e f (p*g))) := by
  let eq : Fin p × Fin g ≃ Fin (p*g) := Fintype.equivFinOfCardEq (by simp)
  have width : a+1+b-1=b+a := by omega
  constructor
  · refine Deg.select id
      (fun y => (( (eq.symm y.2.2).1, y.1),(y.2.1,(eq.symm y.2.2).2)))
      (fun z => (((eq.symm z.2.2).1,Fin.cast width z.1),(z.2.1,(eq.symm z.2.2).2))) ?_
    intro x y z
    have inj (i j : Fin (p*g)) :
        i=j ↔ (eq.symm i).1=(eq.symm j).1 ∧ (eq.symm i).2=(eq.symm j).2 := by
      rw [← Prod.ext_iff,Equiv.apply_eq_iff_eq]
    simp only [ofThin,ThinMatmul.Border.Tensor.prod,thinWire,root,conv,convolution,
      Tensor.prod,mm,inj,Fin.val_cast,id_eq]
    split_ifs <;> simp <;> grind
  · refine Deg.select id
      (fun y => (y.1.2,(y.2.1,eq (y.1.1,y.2.2))))
      (fun z => (Fin.cast width.symm z.1.2,(z.2.1,eq (z.1.1,z.2.2)))) ?_
    intro x y z
    simp only [ofThin,ThinMatmul.Border.Tensor.prod,thinWire,root,conv,convolution,
      mm,Fin.val_cast,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    split_ifs <;> simp <;> grind

theorem root_mirror_prod (a b e f g : ℕ) : Same
    (ofThin ((root K 1 a b).mirror.prod (thinWire K e f g)))
    ((conv K (a+1) b).yz.prod (mm K e f g)) := by
  have p := (root_prod K 1 a b f e g).yz
  rw [one_mul] at p
  exact (Same.prod (Same.refl (ofThin (root K 1 a b)).yz) (mm_yz K f e g).symm).trans
    (p.trans (Same.prod (Same.refl (conv K (a+1) b).yz) (mm_yz K f e g)))

end BorderRank.Tripod.Walk
