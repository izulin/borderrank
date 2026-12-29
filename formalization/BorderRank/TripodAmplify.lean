import BorderRank.TripodInterpolation
import BorderRank.TripodMovingBase

/-! # Exact rank after taking tensor powers

A single interpolation formula handles the whole powered tensor.
The number of copies of the underlying rank-r formula is polynomial in
the power, with exponent fixed by the format. -/
noncomputable section
namespace BorderRank.Tripod
open Finset Interpolation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
universe u
variable {K : Type u} [Field K] {I : Format} {m r n : ℕ}

namespace Exact
theorem pad {A : Tensor K} (h : Exact A m) (le : m ≤ n) : Exact A n :=
  Moving.pad h le

theorem select {A B : Tensor K} (h : Exact A m)
    (x : B.shape.X → A.shape.X) (y : B.shape.Y → A.shape.Y)
    (z : B.shape.Z → A.shape.Z)
    (e : ∀ i j k, A.val (x i) (y j) (z k) = B.val i j k) : Exact B m := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨fun i => f.x (x i),fun j => f.y (y j),fun k => f.z (z k)⟩,?_⟩
  funext i j k
  exact (congrFun (congrFun (congrFun hf (x i)) (y j)) (z k)).trans (e i j k)

theorem crop {a b c d e f : ℕ} (h : Exact (mm K d e f) m)
    (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) : Exact (mm K a b c) m := by
  refine h.select (fun i => (Fin.castLE ha i.1,Fin.castLE hb i.2))
    (fun j => (Fin.castLE hb j.1,Fin.castLE hc j.2))
    (fun k => (Fin.castLE ha k.1,Fin.castLE hc k.2)) ?_
  intro i j k
  simp

end Exact

def tensorPower (A : Tensor K) (m : ℕ) : Tensor K where
  shape := ⟨Fin m → A.shape.X, Fin m → A.shape.Y, Fin m → A.shape.Z⟩
  val i j k := ∏ a, A.val (i a) (j a) (k a)

theorem formula (f : Maps K (unitTensor K r).shape I) (w : Fin m → Index I) :
    ∏ a, entry (Interpolation.image K I r f) (w a) =
      ∑ b : Fin m → Fin r, (∏ a, f.x (w a).1 (b a)) *
        ((∏ a, f.y (w a).2.1 (b a)) * (∏ a, f.z (w a).2.2 (b a))) := by
  have eq (a : Fin m) : entry (Interpolation.image K I r f) (w a) =
      ∑ l : Fin r, f.x (w a).1 l * (f.y (w a).2.1 l * f.z (w a).2.2 l) := by
    simp [entry,Interpolation.image,Maps.act,unitTensor,ite_and,mul_ite]
  simp only [eq,Fintype.prod_sum,prod_mul_distrib]

theorem interpolate_power (T : Tensor K) (h : br T ≤ r) (m : ℕ) :
    Exact (tensorPower T m) ((m+1)^Fintype.card (Index T.shape) * r^m) := by
  obtain ⟨n,hn,f,c,p⟩ := interpolate T h m
  let e : Fin n × (Fin m → Fin r) ≃ Fin (n*r^m) :=
    Fintype.equivFinOfCardEq (by simp)
  apply Exact.pad (m:=n*r^m) _ (Nat.mul_le_mul_right _ hn)
  refine ⟨⟨fun i t => c (e.symm t).1 * ∏ a, (f (e.symm t).1).x (i a) ((e.symm t).2 a),
      fun j t => ∏ a, (f (e.symm t).1).y (j a) ((e.symm t).2 a),
      fun k t => ∏ a, (f (e.symm t).1).z (k a) ((e.symm t).2 a)⟩,?_⟩
  funext i j k
  let w : Fin m → Index T.shape := fun a => (i a,j a,k a)
  rw [Maps.diagonal,← Equiv.sum_comp e,Fintype.sum_prod_type]
  have eq := p (histogram w)
  simp_rw [evaluate,formula,mul_sum] at eq
  simpa only [Equiv.symm_apply_apply,tensorPower,w,entry,mul_assoc] using eq.symm

def block (a m : ℕ) : Fin (a^m) ≃ (Fin m → Fin a) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Fixed block size, arbitrary power, exact rank. -/
theorem amplify_mm (K : Type u) [Field K] (a b c : ℕ) :
    ∃ D : ℕ, ∀ m : ℕ,
      Exact (mm K (a^m) (b^m) (c^m)) ((m+1)^D * br (mm K a b c)^m) := by
  refine ⟨Fintype.card (Index (mm K a b c).shape),?_⟩
  intro m
  have h := interpolate_power (mm K a b c) le_rfl m
  refine h.select (fun i t => (block a m i.1 t,block b m i.2 t))
    (fun j t => (block b m j.1 t,block c m j.2 t))
    (fun k t => (block a m k.1 t,block c m k.2 t)) ?_
  intro i j k
  simp only [tensorPower,mm,Fintype.prod_ite_zero,prod_const_one,forall_and,
    ← funext_iff,Equiv.apply_eq_iff_eq]

end BorderRank.Tripod
