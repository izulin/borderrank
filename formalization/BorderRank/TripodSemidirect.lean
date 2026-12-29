import BorderRank.TripodDiagonal
import BorderRank.Orient
import BorderVandermonde

/-! # Semidirect sums with one shared coordinate

We use the finite monomial degeneration in Li's Lemma 2.3. Convolution
of lengths n and 2n suffices for n blocks. The constant 3 in its cost
disappears when we pass to arbitrarily high powers. -/
noncomputable section
namespace BorderRank.Tripod.Semidirect
open Finset Polynomial Sharing
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {ι : Type} {P : Tensor K} {B : ι → Tensor K}

structure Rows (P : Tensor K) (B : ι → Tensor K) where
  x : ∀ i, (B i).shape.X → P.shape.X
  y : ∀ i, (B i).shape.Y → P.shape.Y
  z : ∀ i, (B i).shape.Z → P.shape.Z
  block : ∀ i a b c, P.val (x i a) (y i b) (z i c) = (B i).val a b c
  apart : ∀ i j, i ≠ j → ∀ a b c, P.val a (y i b) (z j c) = 0

theorem monomial [Infinite K] {A D : Tensor K}
    (x : D.shape.X → A.shape.X) (y : D.shape.Y → A.shape.Y) (z : D.shape.Z → A.shape.Z)
    (p : D.shape.X → ℤ) (q : D.shape.Y → ℤ) (r : D.shape.Z → ℤ)
    (d : D.shape.X → D.shape.Y → D.shape.Z → ℕ)
    (eq : ∀ i j k, A.val (x i) (y j) (z k) ≠ 0 → p i + q j + r k = (d i j k:ℤ))
    (out : ∀ i j k, (if d i j k = 0 then A.val (x i) (y j) (z k) else 0) = D.val i j k) :
    A ⊵ D := by
  refine Deg.curve (fun i j k => X^(d i j k) * C (A.val (x i) (y j) (z k))) ?_ ?_
  · intro i j k
    rw [← out,eval_mul,eval_pow,eval_X,eval_C]
    by_cases h : d i j k = 0 <;> simp [h]
  intro t ht
  refine ⟨⟨fun i a => t^(p i) * point (x i) a,fun j b => t^(q j) * point (y j) b,
    fun k c => t^(r k) * point (z k) c⟩,?_⟩
  intro i j k
  simp only [Maps.act,mul_assoc,← mul_sum,point_sum,eval_mul,eval_pow,eval_X,eval_C]
  by_cases h : A.val (x i) (y j) (z k) = 0
  · simp [h]
  rw [← mul_assoc,← mul_assoc,← zpow_add₀ ht,← zpow_add₀ ht,eq _ _ _ h,zpow_natCast]

def convolution (K : Type u) [Field K] (n : ℕ) :=
  (ofThin (ThinMatmul.Border.convolution K n (2*n))).yz.xy

theorem supply [Infinite K] (n : ℕ) : unitTensor K (3*n) ⊵ convolution K n := by
  have d := (ofThin_ranked (ThinMatmul.Border.convolution_rank K n (2*n))).yz.xy
  apply Deg.trans _ d
  apply (unitTensor.mono K (by omega : n+2*n-1 ≤ 3*n)).trans
  refine Deg.select id id id ?_
  intro i j k
  simp only [Tensor.xy,Tensor.yz,unitTensor]
  split_ifs <;> grind

variable [Fintype ι]
abbrev size (ι : Type) [Fintype ι] := Fintype.card ι

def code (i : ι) := size ι + (Fintype.equivFin ι i).val

theorem code_le (i : ι) : size ι ≤ code i := Nat.le_add_right _ _
theorem code_lt (i : ι) : code i < 2*size ι := by
  have h : (Fintype.equivFin ι i).val < size ι := Fin.isLt _
  unfold code
  omega

theorem code_inj {i j : ι} : code i = code j ↔ i = j := by
  simp [code,← Fin.ext_iff]

def length (i : ι) : Fin (size ι+2*size ι-1) :=
  ⟨code i,by have := code_le i; have := code_lt i;omega⟩
def mate (i : ι) (u : Fin (size ι)) : Fin (2*size ι) :=
  ⟨code i-u.val,by have := code_lt i;omega⟩

def wire (K : Type u) [Field K] (n : ℕ) := mm K 1 1 n
def expanded (B : ι → Tensor K) (i : ι) :=
  (wire K (size ι)).shape.prod (B i).shape

def diagonal (e : Rows P B) : Coeff K (frame (expanded B)) := fun i j k =>
  if i.1=j.1 ∧ j.1=k.1 then
    (wire K (size ι)).val i.2.1 j.2.1 k.2.1 *
      P.val (e.x i.1 i.2.2) (e.y j.1 j.2.2) (e.z k.1 k.2.2)
  else 0

theorem supported (e : Rows P B) : Block (diagonal e) := by
  intro i j k h
  exact ite_eq_right h

theorem slice_eq (e : Rows P B) (i : ι) :
    slice (diagonal e) i = (wire K (size ι)).prod (B i) := by
  apply congrArg (Tensor.mk (expanded B i))
  funext x y z
  simp only [diagonal,ite_true,and_self,e.block]

theorem entry (i j : ι) (u v : Fin (size ι)) :
    (convolution K (size ι)).val (length i) u (mate j v) =
      if u.val+(code j-v.val)=code i then 1 else 0 := by
  simp only [convolution,Tensor.xy,Tensor.yz,ofThin,ThinMatmul.Border.convolution,length,mate]

theorem weight {i j : ι} {u v : Fin (size ι)}
    (h : u.val+(code j-v.val)=code i) :
    (code i : ℤ)^2 + (-2*(code j : ℤ)*u.val) +
       (2*(code j : ℤ)*v.val-(code j : ℤ)^2) =
       (Int.toNat (((code i:ℤ)-code j)^2):ℤ) := by
  rw [Int.toNat_of_nonneg (sq_nonneg _)]
  have e : (code i:ℤ)-code j = u.val - (v.val : ℤ) := by
    have := code_le j
    omega
  linear_combination 2*(code j : ℤ)*e

theorem same (i : ι) (u v : Fin (size ι)) :
    (convolution K (size ι)).val (length i) u (mate i v) = if u=v then 1 else 0 := by
  rw [entry]
  have := code_le i
  split_ifs <;> first | rfl | omega

theorem untwist [Infinite K] (e : Rows P B) :
    (convolution K (size ι)).prod P ⊵ ⟨frame (expanded B),diagonal e⟩ := by
  refine monomial (fun i => (length i.1,e.x i.1 i.2.2))
    (fun j => (j.2.1.2,e.y j.1 j.2.2)) (fun k => (mate k.1 k.2.1.2,e.z k.1 k.2.2))
    (fun i => (code i.1:ℤ)^2)
    (fun j => -2*(code j.1:ℤ)*j.2.1.2.val)
    (fun k => 2*(code k.1:ℤ)*k.2.1.2.val-(code k.1:ℤ)^2)
    (fun i j _ => Int.toNat (((code i.1:ℤ)-code j.1)^2)) ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    dsimp only
    intro h
    by_cases hj : j=k
    · subst k
      apply weight
      by_contra he
      apply h
      rw [entry,ite_eq_right he,zero_mul]
    exact False.elim (h (by rw [e.apart j k hj,mul_zero]))
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
  dsimp only
  by_cases he : i=j
  · subst j
    by_cases hf : i=k
    · subst k
      simp only [sub_self,zero_pow (by decide : 2≠0),Int.toNat_zero,ite_true,diagonal,same,
        and_self]
      have e₁ : x.1.1 = z.1.1 := Subsingleton.elim ..
      have e₂ : x.1.2 = y.1.1 := Subsingleton.elim ..
      simp only [wire,mm,e₁,e₂,true_and]
    simp [diagonal,hf,e.apart i k hf]
  have ne : Int.toNat (((code i:ℤ)-code j)^2) ≠ 0 := by
    have a : (code i:ℤ) ≠ code j := by exact_mod_cast (mt code_inj.mp he)
    have zz := sq_pos_of_ne_zero (sub_ne_zero.mpr a)
    omega
  simp [ne,diagonal,he]

theorem untwist_bound [Infinite K] (s : Spectrum K) (e : Rows P B) :
    s.f (wire K (size ι)) * ∑ i, s.f (B i) ≤ 3*(size ι:ℝ) * s.f P := by
  have h := (diagonal_lower s (diagonal e) (supported e)).trans
     (s.mono (((supply (size ι)).right P).trans (untwist e)))
  simpa only [slice_eq,s.mul,← Finset.mul_sum,s.diag,Nat.cast_mul,Nat.cast_ofNat] using h

end BorderRank.Tripod.Semidirect
