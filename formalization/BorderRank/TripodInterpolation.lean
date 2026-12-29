import BorderRank.Auxiliary
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite interpolation of powers on the Zariski closure

For a fixed format, list monomials with each exponent at most m. A point in
the closure has evaluation vector in the linear span of the evaluation
vectors of actual images. A basis of this span works for every entry of the
m-th tensor power at once. No bound on the degree of a degenerating curve
is required. -/
noncomputable section
namespace BorderRank.Tripod.Interpolation
open Finset Submodule Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
universe u
variable {K : Type u} [Field K] {I : Format} {m r : ℕ}

abbrev Index (I : Format) := I.X × I.Y × I.Z
abbrev Degree (I : Format) (m : ℕ) := Index I → Fin (m+1)

def entry (t : Coeff K I) (i : Index I) := t i.1 i.2.1 i.2.2
def sample (m : ℕ) (t : Coeff K I) (d : Degree I m) : K :=
  ∏ i, entry t i ^ (d i).val

theorem test_pow (i : Index I) (a : ℕ) :
    Test K I (fun t => entry t i ^ a) := by
  induction a with
  | zero => simpa using Test.const (I:=I) (1:K)
  | succ a ih =>
    simp only [pow_succ]
    exact ih.mul (Test.coord ..)

theorem test_sample (d : Degree I m) :
    Test K I (fun t => sample m t d) := by
  suffices ∀ s : Finset (Index I), Test K I (fun t => ∏ i ∈ s, entry t i ^ (d i).val) from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Test.const (I:=I) (1:K)
  | @insert i s h ih =>
    simp only [prod_insert h]
    exact (test_pow i _).mul ih

theorem test_linear (f : (Degree I m → K) →ₗ[K] K) :
    Test K I (fun t => f (sample m t)) := by
  let b := fun d : Degree I m => (point d : Degree I m → K)
  have basis (v : Degree I m → K) : v = ∑ d, v d • b d := by
    ext i
    simp [b,point,Finset.sum_apply,mul_ite]
  have e : (fun t : Coeff K I => f (sample m t)) =
      (fun t : Coeff K I => ∑ d, sample m t d * f (b d)) := by
    funext t
    conv_lhs => rw [basis (sample m t),map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [e]
  exact Test.sum (fun d => (test_sample d).mul (Test.const _))

def image (K : Type u) [Field K] (I : Format) (r : ℕ)
    (f : Maps K (unitTensor K r).shape I) := f.act (unitTensor K r).val

/-- Simultaneous interpolation on an arbitrary family of tensors,
including a spectral sublevel set. -/
theorem interpolate_family {A : Type*} (T : Tensor K) (X : A → Coeff K T.shape)
    (h : ∀ p, Test K T.shape p → (∀ a, p (X a) = 0) → p T.val = 0) (m : ℕ) :
    ∃ (n : ℕ), n ≤ (m+1)^Fintype.card (Index T.shape) ∧
    ∃ (f : Fin n → A) (c : Fin n → K), ∀ d : Degree T.shape m,
      sample m T.val d = ∑ i, c i * sample m (X (f i)) d := by
  let ev := fun f => sample m (X f)
  obtain ⟨S,sub,he,hi⟩ := exists_linearIndependent K (Set.range ev)
  have : Finite S := hi.finite
  let := Fintype.ofFinite S
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have low := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] at low
  have eq : Set.range (fun i => (e i).val) = S := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hv
    exact ⟨e.symm ⟨v,hv⟩,by simp⟩
  have b : sample m T.val ∈ span K (Set.range (fun i => (e i).val)) := by
    rw [eq,he]
    by_contra ht
    obtain ⟨φ,hne,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    apply hne
    apply h _ (test_linear φ)
    intro f
    apply mem_bot (R:=K) |>.mp
    rw [← hzero]
    exact mem_map_of_mem (subset_span (Set.mem_range_self f))
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp b
  have hv : ∀ i, ∃ f, ev f = (e i).val := fun i => sub (e i).property
  choose f hf using hv
  refine ⟨_,low,f,c,?_⟩
  intro d
  have z := congrFun hc.symm d
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at z
  change _ = ∑ i, c i * ev (f i) d
  simp_rw [hf]
  exact z

theorem interpolate (T : Tensor K) (h : br T ≤ r) (m : ℕ) :
    ∃ (n : ℕ), n ≤ (m+1)^Fintype.card (Index T.shape) ∧
    ∃ (f : Fin n → Maps K (unitTensor K r).shape T.shape) (c : Fin n → K),
    ∀ d : Degree T.shape m,
      sample m T.val d = ∑ i, c i * sample m (image K T.shape r (f i)) d :=
  interpolate_family T (image K T.shape r) (br_le_iff.mp h) m

def histogram (w : Fin m → Index I) : Degree I m := fun x =>
  ⟨(univ.filter (fun a => w a = x)).card,Nat.lt_succ_of_le
    ((card_filter_le ..).trans_eq (Fintype.card_fin _))⟩

theorem evaluate (t : Coeff K I) (w : Fin m → Index I) :
    sample m t (histogram w) = ∏ i, entry t (w i) := by
  simpa only [prod_const,sample,histogram] using prod_fiberwise' univ w (entry t)

end BorderRank.Tripod.Interpolation
