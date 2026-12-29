import BorderRank.NetThree
import BorderRank.TripodContract

/-! # The two contractions in the composition of placed arrays

The first contraction reads the new open names and the private labels,
contracts against the original bundle, and outputs two additional formats.
Once those outputs reach the tips, a second contraction applies the three
matrices supplied by the tip operation. -/
noncomputable section
namespace BorderRank.Net.Fan
open Tripod Tripod.Cycle Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {K R S : Type} [Field K] {d e : R → ℕ} {g : S → ℕ}
  {I H A B C : Format}

abbrev ThreeNames {R : Type} (d : R → ℕ) := Labels d × Labels d × Labels d
abbrev Out (A B I H : Format) := Triple A × Triple B × Triple I × Triple H
abbrev Joint (A B I H : Format) := A.prod (B.prod (I.prod H))

def pack (x : Out A B I H) : Triple (Joint A B I H) :=
  ((x.1.1,x.2.1.1,x.2.2.1.1,x.2.2.2.1),
    (x.1.2.1,x.2.1.2.1,x.2.2.1.2.1,x.2.2.2.2.1),
    (x.1.2.2,x.2.1.2.2,x.2.2.1.2.2,x.2.2.2.2.2))

def unpack (x : Triple (Joint A B I H)) : Out A B I H :=
  ((x.1.1,x.2.1.1,x.2.2.1),
    (x.1.2.1,x.2.1.2.1,x.2.2.2.1),
    (x.1.2.2.1,x.2.1.2.2.1,x.2.2.2.2.1),
    (x.1.2.2.2,x.2.1.2.2.2,x.2.2.2.2.2))

def packEquiv (A B I H : Format) : Out A B I H ≃ Triple (Joint A B I H) :=
  ⟨pack,unpack,fun _ => rfl,fun _ => rfl⟩

def apply3 (f : Labels e → Labels g → Labels d)
    (x : ThreeNames e) (y : ThreeNames g) : ThreeNames d :=
  (f x.1 y.1,f x.2.1 y.2.1,f x.2.2 y.2.2)

def emit (P : Outlet K g I) (x : Triple I) (u : ThreeNames g) :=
  P.value u.1 u.2.1 u.2.2 x.1 x.2.1 x.2.2

def location (f : Labels e → Labels g → Labels d) (P : Outlet K g I) (M : Outlet K g H)
    (x : ThreeNames e × Out A B I H)
    (u : (ThreeNames d × Triple B) × ThreeNames g × Triple A) :=
  point (apply3 f x.1 u.2.1) u.1.1 *
    point x.2.1 u.2.2 * point x.2.2.1 u.1.2 *
    emit P x.2.2.2.1 u.2.1 * emit M x.2.2.2.2 u.2.1

def finalMap (φ : Maps K (Joint A B I H) C)
    (x : ThreeNames e × Triple C) (t : ThreeNames e × Out A B I H) :=
  point x.1 t.1 * (φ.x x.2.1 (pack t.2).1 * φ.y x.2.2.1 (pack t.2).2.1 *
    φ.z x.2.2.2 (pack t.2).2.2)

def readout (D : Bundle K d) (x : ThreeNames d × Triple D.I) :=
  D.val x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2

variable [Fintype S] [DecidableEq S]

def middle (D : Bundle K d) (U : Bundle K g) (f : Labels e → Labels g → Labels d)
    (P : Outlet K g I) (M : Outlet K g H)
    (x : ThreeNames e × Out U.I D.I I H) :=
  ∑ u : ThreeNames g, readout U (u,x.2.1) *
    (readout D (apply3 f x.1 u,x.2.2.1) *
      (emit P x.2.2.2.1 u * emit M x.2.2.2.2 u))

variable [Fintype R] [DecidableEq R]

theorem first_sum (D : Bundle K d) (U : Bundle K g) (f : Labels e → Labels g → Labels d)
    (P : Outlet K g I) (M : Outlet K g H)
    (x : ThreeNames e × Out U.I D.I I H) :
    middle D U f P M x = ∑ u, location f P M x u * (readout D u.1 * readout U u.2) := by
  rw [middle,Fintype.sum_prod_type (f:=fun u => location f P M x u * (readout D u.1 * readout U u.2)),
    Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro u
  rw [Finset.sum_comm]
  simp only [location,Fintype.sum_prod_type (α₁:=ThreeNames d) (α₂:=Triple D.I)]
  simp [point,ite_mul,mul_ite]
  ring

theorem tip_sum (φ : Maps K (Joint A B I H) C) (t : Coeff K (Joint A B I H))
    (x : Triple C) :
    φ.act t x.1 x.2.1 x.2.2 =
      ∑ u : Out A B I H,
        (φ.x x.1 (pack u).1 * φ.y x.2.1 (pack u).2.1 * φ.z x.2.2 (pack u).2.2) *
        t (pack u).1 (pack u).2.1 (pack u).2.2 := by
  let g (u : Triple (Joint A B I H)) :=
    (φ.x x.1 u.1 * φ.y x.2.1 u.2.1 * φ.z x.2.2 u.2.2) * t u.1 u.2.1 u.2.2
  apply Eq.trans _ ((packEquiv A B I H).sum_comp g).symm
  simp only [g,Fintype.sum_prod_type,Maps.act,mul_sum,mul_assoc]

theorem last_sum (D : Bundle K d) (U : Bundle K g) (f : Labels e → Labels g → Labels d)
    (P : Outlet K g I) (M : Outlet K g H)
    (merge : Coeff K U.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C)
    (φ : Maps K (Joint U.I D.I I H) C) (hm : ∀ u v, merge u v = φ.act (times u v))
    (x : ThreeNames e × Triple C) :
    readout (attach D U f P M merge) x = ∑ t, finalMap φ x t * middle D U f P M t := by
  rw [Fintype.sum_prod_type (α₁:=ThreeNames e) (α₂:=Out U.I D.I I H)]
  simp only [finalMap,mul_assoc,← Finset.mul_sum,point_sum]
  unfold middle
  simp only [mul_sum]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type (α₁:=Labels g) (α₂:=Labels g × Labels g)]
  simp only [Fintype.sum_prod_type (α₁:=Labels g) (α₂:=Labels g),readout,Cycle.attach]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  apply Fintype.sum_congr
  intro c
  erw [hm,tip_sum φ _ x.2]
  apply Fintype.sum_congr
  intro u
  simp only [times,pack,apply3,emit,mul_assoc]

end BorderRank.Net.Fan
