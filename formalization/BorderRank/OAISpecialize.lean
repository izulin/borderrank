import OAI.LinearAlgebra.MatrixExponent.Specialization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Simultaneous specialization of a finite set of coefficients

A finitely generated ℤ-algebra in a field has a finite residue field.
The first two facts adapt the argument of OpenAI's MatrixExponent
Specialization.lean (Apache 2.0). Here we retain the map on the
original generators instead of just a rank witness.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Classical
namespace BorderRank.OAI

private theorem jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I h
  by_cases hi : I = ⊥
  · subst I
    apply bot_unique
    intro x hx
    change x = 0
    have e := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    omega
  have : I.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hi
  exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_residue (K : Type) [Field K] [Algebra ℤ K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  cases Subsingleton.elim (inferInstance : Algebra ℤ K) (Ring.toIntAlgebra K)
  have := jacobson
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  let I : Ideal ℤ := (⊥ : Ideal K).under ℤ
  have hi : I.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  have : Finite (ℤ ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hi Int.not_isField)
  have : Module.Finite (ℤ ⧸ I) (K ⧸ (⊥ : Ideal K)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (K ⧸ (⊥ : Ideal K)) := Module.finite_of_finite (ℤ ⧸ I)
  exact Finite.of_equiv _ (RingEquiv.quotientBot K).toEquiv

variable {F : Type} [Field F]
abbrev coeffs (n : Finset F) := Algebra.adjoin ℤ (n : Set F)

structure Residue (n : Finset F) where
  K : Type
  [fld : Field K]
  [fin : Finite K]
  send : coeffs n →+* K

attribute [instance] Residue.fld Residue.fin

def residue (n : Finset F) : Residue n := by
  let R := coeffs n
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite n.finite_toSet
  let I : Ideal R := (Ideal.exists_maximal R).choose
  have : I.IsMaximal := (Ideal.exists_maximal R).choose_spec
  let _ := Ideal.Quotient.field I
  have : Finite (R ⧸ I) := finite_residue _
  exact ⟨R ⧸ I, Ideal.Quotient.mk I⟩

structure Tower (F : Type) [Field F] where
  src : ∀ n : Finset F, Residue n

namespace Tower
variable (P : Tower F)

abbrev K (n : Finset F) := AlgebraicClosure (P.src n).K

def eval (n : Finset F) : coeffs n →+* P.K n :=
  (algebraMap (P.src n).K (P.K n)).comp (P.src n).send

def reduce (n : Finset F) (x : F) : P.K n :=
  if h : x ∈ coeffs n then P.eval n ⟨x,h⟩ else 0

theorem reduce_of_mem {n : Finset F} {x : F} (h : x ∈ coeffs n) :
    P.reduce n x = P.eval n ⟨x,h⟩ := dite_eq_left h

@[simp] theorem reduce_zero (n : Finset F) : P.reduce n 0 = 0 :=
  (P.reduce_of_mem (coeffs n).zero_mem).trans (map_zero _)

@[simp] theorem reduce_one (n : Finset F) : P.reduce n 1 = 1 :=
  (P.reduce_of_mem (coeffs n).one_mem).trans (map_one _)

theorem available (x : F) : ∀ᶠ n in (atTop : Filter (Finset F)), x ∈ coeffs n := by
  filter_upwards [eventually_ge_atTop ({x} : Finset F)] with n hn
  exact Algebra.subset_adjoin (Finset.singleton_subset_iff.mp hn)

theorem eventually_add (x y : F) :
    ∀ᶠ n in atTop, P.reduce n (x+y) = P.reduce n x + P.reduce n y := by
  filter_upwards [available x,available y] with n a b
  rw [P.reduce_of_mem a,P.reduce_of_mem b,P.reduce_of_mem ((coeffs n).add_mem a b)]
  exact map_add (P.eval n) ⟨x,a⟩ ⟨y,b⟩

theorem eventually_mul (x y : F) :
    ∀ᶠ n in atTop, P.reduce n (x*y) = P.reduce n x * P.reduce n y := by
  filter_upwards [available x,available y] with n a b
  rw [P.reduce_of_mem a,P.reduce_of_mem b,P.reduce_of_mem ((coeffs n).mul_mem a b)]
  exact map_mul (P.eval n) ⟨x,a⟩ ⟨y,b⟩

end Tower
end BorderRank.OAI
