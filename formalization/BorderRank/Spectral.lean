import BorderRank.Rank
import BorderRank.TripodConversion
import BorderRank.TripodShape

/-! Finite-size spectral estimates on coordinate tensors. -/
noncomputable section
namespace BorderRank
open Tripod Real
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u
variable {K : Type u} [Field K]

def Tensor.sum (A B : Tensor K) : Tensor K where
  shape := ⟨A.shape.X ⊕ B.shape.X,A.shape.Y ⊕ B.shape.Y,A.shape.Z ⊕ B.shape.Z⟩
  val
    | .inl i, .inl j, .inl k => A.val i j k
    | .inr i, .inr j, .inr k => B.val i j k
    | _, _, _ => 0

/-- A set of tensors in one format cut out by polynomial equations. -/
def Closed (I : Format) (s : Coeff K I → Prop) : Prop :=
  ∀ t, (∀ p, Test K I p → (∀ v, s v → p v = 0) → p t = 0) → s t

structure Spectrum (K : Type u) [Field K] where
  f : Tensor K → ℝ
  nonneg : ∀ X, 0 ≤ f X
  diag : ∀ r, f (unitTensor K r) = r
  sum : ∀ X Y, f (X.sum Y) = f X + f Y
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  restrict : ∀ (A : Tensor K) {I} (m : Maps K A.shape I), f ⟨I,m.act A.val⟩ ≤ f A
  closed : ∀ (I : Format) (t : ℝ), Closed I (fun v => f ⟨I,v⟩ ≤ t)

namespace Spectrum
variable (s : Spectrum K) {X Y : Tensor K}

theorem mono (h : X ⊵ Y) : s.f Y ≤ s.f X :=
  s.closed Y.shape (s.f X) Y.val fun p hp hzero =>
    h p hp fun m => hzero _ (s.restrict _ m)

theorem approx (h : X ⊵ Y) {L : ℝ} (hl : L < s.f Y) :
    ∃ m : Maps K X.shape Y.shape, L < s.f ⟨Y.shape,m.act X.val⟩ := by
  by_contra! hh
  apply hl.not_ge
  exact s.closed Y.shape L Y.val fun p hp hzero =>
    h p hp fun m => hzero _ (hh m)

theorem le_br (X : Tensor K) : s.f X ≤ br X := by
  simpa only [s.diag] using s.mono (realizes X)

theorem copies (X : Tensor K) (r : ℕ) : s.f (batch r X) = r * s.f X := by
  rw [s.mul,s.diag]

theorem price {a b : ℕ} (h : Conv a X b Y) : b * s.f Y ≤ a * s.f X := by
  simpa only [s.copies] using s.mono (X := batch a X) (Y := batch b Y) h

end Spectrum

def center (h : Arms) (X : Tensor K) : ℝ :=
  (Fintype.card X.shape.X : ℝ)^h.X * (Fintype.card X.shape.Y : ℝ)^h.Y *
    (Fintype.card X.shape.Z : ℝ)^h.Z

theorem center_mul (h : Arms) (X Y : Tensor K) :
    center h (X.prod Y) = center h X * center h Y := by
  unfold center
  rw [show Fintype.card (X.prod Y).shape.X = _ from Fintype.card_prod X.shape.X Y.shape.X,
    show Fintype.card (X.prod Y).shape.Y = _ from Fintype.card_prod X.shape.Y Y.shape.Y,
    show Fintype.card (X.prod Y).shape.Z = _ from Fintype.card_prod X.shape.Z Y.shape.Z]
  simp only [Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- The center inequality and the three wire prices are the inputs
from arithmetic tensor geometry. The wire shared by the first two legs
has length h.X + h.Y and analogously for the other two. -/
structure Contact (K : Type u) [Field K] (h : Arms) extends Spectrum K where
  bound : ∀ X, f X ≤ center h X
  xy : ∀ n, f (mm K 1 n 1) = (n:ℝ)^(h.X+h.Y)
  yz : ∀ n, f (mm K 1 1 n) = (n:ℝ)^(h.Y+h.Z)
  xz : ∀ n, f (mm K n 1 1) = (n:ℝ)^(h.X+h.Z)

namespace Contact
variable {h : Arms} (s : Contact K h) {X Y : Tensor K}

def gap (X : Tensor K) := 1 + log (center h X / s.f X)

theorem gap_ge (hx : 0 < s.f X) : 1 ≤ s.gap X :=
  le_add_of_nonneg_right (log_nonneg ((one_le_div hx).mpr (s.bound X)))

theorem gap_mul (hx : 0 < s.f X) (hy : 0 < s.f Y) :
    s.gap (X.prod Y) = s.gap X + s.gap Y - 1 := by
  have a := hx.trans_le (s.bound X)
  have b := hy.trans_le (s.bound Y)
  unfold gap
  rw [s.mul,center_mul,mul_div_mul_comm,Real.log_mul (by positivity) (by positivity)]
  ring

def system : System (Tensor K) where
  f := s.f
  gap := s.gap
  prod := Tensor.prod
  conv := Conv
  drop := fun {_ _ X} le => (unitTensor.mono K le).right X
  comp := fun a b => Deg.trans a b
  scale := fun a n => Conv.scale a n
  prodRight := fun a Z => Conv.right a Z
  prodLeft := fun a Z => Conv.left a Z
  f_mul := s.mul
  gap_ge := s.gap_ge
  gap_mul := s.gap_mul
  mono := fun a => s.price a


theorem mm_split (K : Type u) [Field K] (a b c d e f : ℕ) :
    mm K (a*d) (b*e) (c*f) ⊵ (mm K a b c).prod (mm K d e f) := by
  let j (m n : ℕ) : Fin m × Fin n ≃ Fin (m*n) := Fintype.equivFinOfCardEq (by simp)
  refine Deg.select (fun i => (j a d (i.1.1,i.2.1),j b e (i.1.2,i.2.2)))
    (fun i => (j b e (i.1.1,i.2.1),j c f (i.1.2,i.2.2)))
    (fun i => (j a d (i.1.1,i.2.1),j c f (i.1.2,i.2.2))) ?_
  intro i k l
  simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split_ifs <;> grind

theorem mm_mul (a b c d e f : ℕ) :
    s.f (mm K (a*d) (b*e) (c*f)) = s.f (mm K a b c) * s.f (mm K d e f) := by
  rw [← s.mul]
  exact le_antisymm (s.mono (mm_multiply K a b c d e f)) (s.mono (mm_split K a b c d e f))

theorem mm_price (a b c : ℕ) :
    s.f (mm K a b c) = (a:ℝ)^(h.X+h.Z) * (b:ℝ)^(h.X+h.Y) * (c:ℝ)^(h.Y+h.Z) := by
  have e := s.mm_mul a b 1 1 1 c
  have f := s.mm_mul a 1 1 1 b 1
  simp only [Nat.mul_one,Nat.one_mul] at e f
  rw [e,f,s.xz,s.xy,s.yz]

theorem mm_center {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    center h (mm K a b c) = s.f (mm K a b c) := by
  rw [s.mm_price]
  simp only [center, mm, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.rpow_add (show (0:ℝ) < a by positivity),Real.rpow_add (show (0:ℝ) < b by positivity),
    Real.rpow_add (show (0:ℝ) < c by positivity)]
  ring

theorem mm_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < s.f (mm K a b c) := by rw [s.mm_price]; positivity

theorem mm_gap {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    s.gap (mm K a b c) = 1 := by
  rw [gap,s.mm_center ha hb hc,div_self (s.mm_pos ha hb hc).ne',log_one,add_zero]

theorem square_price (s : Contact K symmetric) {n : ℕ} (hn : 0 < n) :
    s.f (square K n) = (n:ℝ)^(9/4:ℝ) := by
  rw [s.mm_price,← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
  norm_num [symmetric]

end Contact
end BorderRank
