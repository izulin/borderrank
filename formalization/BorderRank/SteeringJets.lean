import BorderBlock
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Interpolation for lengthening.  Work in local coordinates X + αᵢ and use
all coefficients through order c.  Hermite interpolation recovers every
coefficient of order below k(c+1), including in positive characteristic.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Jets
open Polynomial
universe u
variable {F : Type u} [Field F] {k : ℕ}

def short (F : Type u) [Field F] (d : ℕ) : Submodule F F[X] where
  carrier := {p | ∀ i, d ≤ i → p.coeff i = 0}
  add_mem' := by
    intro p q hp hq i hi
    simp [coeff_add,hp _ hi,hq _ hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by
    intro a p hp i hi
    simp [coeff_smul,hp _ hi]

def jetMap (α : Fin k → F) (c : ℕ) :
    short F (k*(c+1)) →ₗ[F] (Fin k × Fin (c+1) → F) where
  toFun p ij := (p.val.comp (X+C (α ij.1))).coeff ij.2.val
  map_add' := by
    intro p q
    funext ij
    simp [add_comp,coeff_add]
  map_smul' := by
    intro a p
    funext ij
    simp [smul_eq_C_mul,mul_comp,coeff_C_mul]

theorem jet_injective (α : Fin k → F) (hα : Function.Injective α) (c : ℕ) :
    (jetMap α c).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have hd : ∏ i, (X-C (α i))^(c+1) ∣ p.val := by
    apply Fintype.prod_dvd_of_coprime
    · exact fun _ _ h => (pairwise_coprime_X_sub_C hα h).pow
    intro i
    have hv : X^(c+1) ∣ p.val.comp (X+C (α i)) := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      exact congrFun hp (i,⟨j,hj⟩)
    obtain ⟨g,hg⟩ := hv
    refine ⟨g.comp (X-C (α i)),?_⟩
    have h := congrArg (fun t : F[X] => t.comp (X-C (α i))) hg
    simpa [comp_assoc,add_comp,mul_comp,pow_comp] using h
  apply Subtype.ext
  change p.val = 0
  by_contra hp0
  have hdeg := natDegree_le_of_dvd hd hp0
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)] at hdeg
  simp [natDegree_pow] at hdeg
  exact hp0 (leadingCoeff_eq_zero.mp (coeff_natDegree.symm.trans (p.property _ hdeg)))

def extract (α : Fin k → F) (hα : Function.Injective α) (c d : ℕ) :
    (Fin k × Fin (c+1) → F) →ₗ[F] F where
  toFun g :=
    (((jetMap α c).exists_leftInverse_of_injective (jet_injective α hα c)).choose g).val.coeff d
  map_add' := by intro g h; simp [coeff_add]
  map_smul' := by intro a g; simp [coeff_smul]

def weight (α : Fin k → F) (hα : Function.Injective α) (c d : ℕ) (i : Fin k)
    (j : Fin (c+1)) := extract α hα c d (Pi.single (i,j) 1)

theorem hermite (α : Fin k → F) (hα : Function.Injective α) (c d : ℕ)
    (p : F[X]) (hp : p.natDegree < k*(c+1)) :
    (∑ i, ∑ j : Fin (c+1), (p.comp (X+C (α i))).coeff j.val * weight α hα c d i j)
      = p.coeff d := by
  let q : short F (k*(c+1)) :=
    ⟨p,fun _ h => coeff_eq_zero_of_natDegree_lt (hp.trans_le h)⟩
  let z := jetMap α c q
  have recov : extract α hα c d z = p.coeff d := by
    have h := ((jetMap α c).exists_leftInverse_of_injective (jet_injective α hα c)).choose_spec
    exact congrArg (fun p : short F (k*(c+1)) => p.val.coeff d) (LinearMap.congr_fun h q)
  rw [← recov]
  conv_rhs => rw [← Finset.univ_sum_single z, map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have eh : Pi.single (i,j) (z (i,j)) = z (i,j) •
      (Pi.single (i,j) 1 : Fin k × Fin (c+1) → F) := by
    funext a
    simp [Pi.single_apply]
  rw [eh,map_smul]
  rfl

def base (α : Fin k → F) := ∏ i, (X-C (α i))

theorem base_monic (α : Fin k → F) : (base α).Monic :=
  monic_prod_of_monic Finset.univ (fun i => X-C (α i)) (fun _ _ => monic_X_sub_C _)

theorem base_degree (α : Fin k → F) : (base α).natDegree = k := by
  rw [base,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

def lift (α : Fin k → F) (u : ℕ) : F[X] := (base α)^(u/k) * X^(u%k)

theorem lift_monic (α : Fin k → F) (u : ℕ) : (lift α u).Monic :=
  ((base_monic α).pow _).mul (monic_X_pow _)

theorem lift_degree (α : Fin k → F) (u : ℕ) : (lift α u).natDegree = u := by
  rw [lift,natDegree_mul ((base_monic α).pow _).ne_zero (monic_X_pow _).ne_zero,
    natDegree_pow,base_degree,natDegree_X_pow,Nat.div_add_mod']

theorem lift_zero (α : Fin k → F) (i : Fin k) {u j : ℕ} (h : j < u/k) :
    ((lift α u).comp (X+C (α i))).coeff j = 0 := by
  have hd : X^(u/k) ∣ (lift α u).comp (X+C (α i)) := by
    have hd : X-C (α i) ∣ base α := Finset.dvd_prod_of_mem (fun j => X-C (α j)) (Finset.mem_univ i)
    obtain ⟨g,hg⟩ := hd
    rw [lift,hg,mul_comp,pow_comp,mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact X_pow_dvd_iff.mp hd j h

theorem product_moment (α : Fin k → F) (hα : Function.Injective α) (hk : 0 < k)
    {u v w : ℕ} (hw : u+v ≤ w) :
    (∑ i, ∑ j : Fin (w/k+1),
      (((lift α u).comp (X+C (α i))) * ((lift α v).comp (X+C (α i)))).coeff j.val *
        weight α hα (w/k) w i j) = if u+v=w then 1 else 0 := by
  have hdeg : (lift α u * lift α v).natDegree = u+v := by
    rw [natDegree_mul (lift_monic α _).ne_zero (lift_monic α _).ne_zero,
      lift_degree,lift_degree]
  have hlt : (lift α u * lift α v).natDegree < k*(w/k+1) := by
    rw [hdeg,Nat.mul_comm]
    exact hw.trans_lt ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _))
  simp_rw [← mul_comp]
  rw [hermite _ _ _ _ _ hlt]
  split
  · rename_i h
    rw [← h,← hdeg,coeff_natDegree]
    exact ((lift_monic α _).mul (lift_monic α _))
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end BorderRank.Steering.Jets
