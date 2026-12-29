import BorderRank.SteeringSectors

/-!
Reader translations for one Farey interval p/d < q/e. The determinant
identity d q = p e + 1 turns the x exponent into a base-dL code at each
degree. The quotient and remainder recover both the translation and the
second lattice coordinate, even when the degree window is truncated.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border

universe u

structure Wedge where
  p : ℕ
  d : ℕ
  q : ℕ
  e : ℕ
  hd : 0 < d
  he : 0 < e
  hp : p ≤ d
  hq : q ≤ e
  det : d*q=p*e+1

namespace Wedge

variable (f : Wedge) {G H K L W : ℕ}

def deg (u v : ℕ) := f.d*u+f.e*v
def first (u v : ℕ) := f.p*u+f.q*v

theorem left_code (u v : ℕ) : f.d*f.first u v = f.p*f.deg u v + v := by
  unfold first deg
  linear_combination (norm := ring) v * f.det

theorem right_code (u v : ℕ) : f.e*f.first u v + u = f.q*f.deg u v := by
  unfold first deg
  rw [show f.q*(f.d*u+f.e*v) = f.d*f.q*u + f.e*(f.q*v) by ring,f.det]
  ring

theorem first_le (u v : ℕ) : f.first u v ≤ f.deg u v :=
  Nat.add_le_add (Nat.mul_le_mul_right u f.hp) (Nat.mul_le_mul_right v f.hq)

abbrev Grid (G K : ℕ) :=
  { w : Fin (K+G) × Fin (K+G) // K ≤ f.deg w.1.val w.2.val ∧ f.deg w.1.val w.2.val < K+G }

variable {f}
def xind (w : f.Grid G K) := w.val.1.val
def yind (w : f.Grid G K) := w.val.2.val
def total (w : f.Grid G K) := f.deg (xind w) (yind w)
def firstX (w : f.Grid G K) := f.first (xind w) (yind w)
theorem inside (w : f.Grid G K) : K ≤ total w ∧ total w < K+G := w.property

variable (f)
/-- The weighted monomial multiplication with weights d and e. -/
@[reducible] def weighted (F : Type u) [Field F] (G K : ℕ) : Tensor F where
  L := f.Grid G 0
  M := f.Grid G K
  R := f.Grid G K
  val x y z := if xind x + xind y = xind z ∧ yind x + yind y = yind z then 1 else 0

variable {f}
def heldPoint (hg : G + f.d + f.e ≤ H) (x : f.Grid G 0) : Band H 0 :=
  point (total x + f.d + f.e) (firstX x + f.p + f.q)
    (by have := inside x; omega)
    (by
      have h : firstX x ≤ total x := f.first_le _ _
      have := f.hp; have := f.hq; omega)

theorem strict_slope (hg : G + f.d + f.e ≤ H) (x : f.Grid G 0) :
    f.p*excess (heldPoint hg x) < f.d*xpos (heldPoint hg x) ∧
    f.e*xpos (heldPoint hg x) < f.q*excess (heldPoint hg x) := by
  have hl : f.d*firstX x = f.p*total x + yind x := f.left_code _ _
  have hr : f.e*firstX x + xind x = f.q*total x := f.right_code _ _
  change f.p*(total x + f.d + f.e) < f.d*(firstX x + f.p + f.q) ∧
    f.e*(firstX x + f.p + f.q) < f.q*(total x + f.d + f.e)
  constructor <;> nlinarith only [hl,hr,f.det,Nat.zero_le (yind x),Nat.zero_le (xind x)]

variable (f)
def origin (K : ℕ) := f.p*K/f.d
def room (K : ℕ) := (f.e-f.q)*K/f.e
variable {f}
theorem origin_le (y : f.Grid G K) : f.origin K ≤ firstX y := by
  have hl : f.d*firstX y = f.p*total y + yind y := f.left_code _ _
  apply Nat.le_of_mul_le_mul_left _ f.hd
  unfold origin
  exact (Nat.mul_div_le _ _).trans
    ((Nat.mul_le_mul_left _ (inside y).1).trans (by omega))

theorem room_le (y : f.Grid G K) : firstX y + f.room K ≤ total y := by
  have hr : f.e*firstX y + xind y = f.q*total y := f.right_code _ _
  apply Nat.le_of_mul_le_mul_left _ f.he
  rw [Nat.mul_add]
  have h := Nat.mul_div_le ((f.e-f.q)*K) f.e
  have h' := Nat.mul_le_mul_left (f.e-f.q) (inside y).1
  change f.e * f.room K ≤ _ at h
  rw [Nat.sub_mul _ _ (total y)] at h'
  have := Nat.mul_le_mul_right (total y) f.hq
  omega

def coord (y : f.Grid G K) (L : ℕ) (j : Fin W) := firstX y - f.origin K + j.val*L

theorem coord_le (y : f.Grid G K) (j : Fin W)
    (hw : (W-1)*L ≤ f.origin K + f.room K) : coord y L j ≤ total y := by
  have := Nat.mul_le_mul_right L (show j.val ≤ W-1 by omega)
  have := f.origin_le y
  have := f.room_le y
  unfold coord
  omega

def readerIn (hg : G+f.d+f.e ≤ H) (hw : (W-1)*L ≤ f.origin K + f.room K)
    (y : f.Grid G K) (j : Fin W) : Band H K :=
  point (total y-K) (coord y L j)
    (by have := inside y; omega)
    (by have := coord_le y j hw; have := inside y; omega)

def readerOut (hg : G+f.d+f.e ≤ H) (hw : (W-1)*L ≤ f.origin K + f.room K)
    (z : f.Grid G K) (j : Fin W) : Band H K :=
  point (total z-K+f.d+f.e) (coord z L j+f.p+f.q)
    (by have := inside z; omega)
    (by
      have := coord_le z j hw
      have := inside z
      have := f.hp; have := f.hq; omega)

theorem recover_digits {d L j m y z : ℕ}
    (hy : y < d*L) (hz : z < d*L) (h : y + j*(d*L) = z + m*(d*L)) :
    j=m ∧ y=z := by
  rcases lt_trichotomy j m with lt|eq|gt
  · have := Nat.mul_le_mul_right (d*L) (show j+1 ≤ m by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  · subst j; omega
  · have := Nat.mul_le_mul_right (d*L) (show m+1 ≤ j by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega

theorem translate_iff (hd : K+H ≤ f.d*f.e*L)
    (hg : G + f.d + f.e ≤ H) (hw : (W-1)*L ≤ f.origin K + f.room K)
    (x : f.Grid G 0) (y z : f.Grid G K) (j m : Fin W) :
    (excess (heldPoint hg x) + excess (readerIn hg hw y j) = excess (readerOut hg hw z m) ∧
      xpos (heldPoint hg x) + xpos (readerIn hg hw y j) = xpos (readerOut hg hw z m)) ↔
    (xind x+xind y=xind z ∧ yind x+yind y=yind z) ∧ j=m := by
  change (total x+f.d+f.e+(total y-K)=total z-K+f.d+f.e ∧
    firstX x+f.p+f.q+coord y L j=coord z L m+f.p+f.q) ↔ _
  have hy := inside y
  have hz := inside z
  have hy' := origin_le y
  have hz' := origin_le z
  unfold coord
  constructor
  · rintro ⟨he,hx⟩
    have he' : f.deg (xind x+xind y) (yind x+yind y) = total z := by
      have : total x + total y = total z := by omega
      rw [← this]
      unfold total deg; ring
    have hx' : f.first (xind x+xind y) (yind x+yind y) + j.val*L =
        firstX z + m.val*L := by
      rw [show f.first (xind x+xind y) (yind x+yind y) = firstX x + firstX y by
        unfold firstX first; ring]
      omega
    have hcode := congrArg (f.d * ·) hx'
    unfold firstX at hcode
    rw [Nat.mul_add, Nat.mul_add f.d (f.first (xind z) (yind z)), f.left_code,
      f.left_code, he', show f.d*(j.val*L)=j.val*(f.d*L) by ring,
      show f.d*(m.val*L)=m.val*(f.d*L) by ring] at hcode
    change f.p*total z+_+_=f.p*total z+_+_ at hcode
    have hbound : total z < f.e*(f.d*L) := by
      rw [show f.e*(f.d*L) = f.d*f.e*L by ring]; omega
    have hz'' : yind z < f.d*L := by
      apply Nat.lt_of_mul_lt_mul_left (a := f.e)
      change f.d*xind z + f.e*yind z < _ at hbound
      omega
    have hxy : yind x+yind y < f.d*L := by
      apply Nat.lt_of_mul_lt_mul_left (a := f.e)
      rw [← he'] at hbound
      unfold deg at hbound
      omega
    obtain ⟨hj,heY⟩ := recover_digits hxy hz'' (by omega : _ + j.val*(f.d*L) =
      _ + m.val*(f.d*L))
    rw [heY] at he'
    change f.d*(xind x+xind y)+f.e*yind z = f.d*xind z+f.e*yind z at he'
    exact ⟨⟨Nat.eq_of_mul_eq_mul_left f.hd (by omega), heY⟩, Fin.ext hj⟩
  · rintro ⟨⟨he,hx⟩,rfl⟩
    have hdeg : total x + total y = total z := by
      unfold total deg
      rw [← he, ← hx]
      ring
    have hpos : firstX x + firstX y = firstX z := by
      unfold firstX first
      rw [← he, ← hx]
      ring
    omega

theorem translate (F : Type u) [Field F] (hd : K+H ≤ f.d*f.e*L)
    (hg : G + f.d + f.e ≤ H) (hw : (W-1)*L ≤ f.origin K + f.room K) :
    Deg (sector F K (heldPoint hg)) ((f.weighted F G K).prod (ThinMatmul.Border.dot F W)) := by
  refine Deg.select Prod.fst (fun y => readerIn hg hw y.1 y.2)
    (fun z => readerOut hg hw z.1 z.2) ?_
  rintro ⟨x,_⟩ ⟨y,j⟩ ⟨z,m⟩
  dsimp only
  simp only [translate_iff hd hg hw, Tensor.prod, weighted, dot]
  split_ifs <;> simp <;> grind

end Wedge
end BorderRank.Steering
