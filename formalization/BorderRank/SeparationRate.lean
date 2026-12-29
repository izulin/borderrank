import BorderRank.AsymptoticPrice
import BorderRank.AvailableOverFields
import BorderRank.Established

/-! The exponent is defined using arithmetic circuits. The price is also
the limit of the roots of the actual ordinary ranks, over the original field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank
open _root_.OAI.LinearAlgebra.MatrixExponent
open Real Filter
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {a b c : ℕ}

namespace Manuscript
open Tripod.Capped.Rect

theorem asymptotic_rank (F : Type u) [Field F] (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (rank (mm F (a^m) (b^m) (c^m)) : ℝ)^((m:ℝ)⁻¹)) atTop
      (𝓝 (exp (price (log a) (log b) (log c)))) := by
  have h := rank_limit F ha hb hc
  rw [Rectangle.exponent_eq F (log_natCast_nonneg _) (log_natCast_nonneg _)
    (log_natCast_nonneg _),U_eq_price (log_natCast_nonneg _) (log_natCast_nonneg _)
    (log_natCast_nonneg _)] at h
  exact h

theorem square_limit (F : Type u) [Field F] {N : ℕ} (hN : 0 < N) :
    Tendsto (fun m : ℕ => (rank (square F (N^m)) : ℝ)^((m:ℝ)⁻¹)) atTop
      (𝓝 ((N:ℝ)^omega F)) := by
  have h := asymptotic_rank F hN hN hN
  have e : price (log N) (log N) (log N) = log N * (9/4) := by
    rcases (log_natCast_nonneg (N)).eq_or_lt with eq|p
    · simp [← eq,price]
    rw [price_sorted p p p le_rfl le_rfl,ite_eq_left (by nlinarith [mul_pos p p]), Tripod.curve]
    field_simp
    ring
  rw [e,← omega_eq F,← rpow_def_of_pos (by positivity : (0:ℝ) < N)] at h
  exact h

/-- Finite border rank compared directly with the asymptotic rank of
one square, with the circuit exponent left in its original definition. -/
theorem separation :
    ∃ c C : ℝ, 1/11550 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ {K : Type u} [Field K],
      ∀ N : ℕ, N₀ ≤ N →
      let A := square K N
      let P := (N:ℝ)^omega K
      Tendsto (fun m : ℕ => (rank (square K (N^m)) : ℝ)^((m:ℝ)⁻¹)) atTop (𝓝 P) ∧
      P * (log N)^c ≤ borderRank A ∧ (borderRank A:ℝ) ≤ C*P*√(log N) ∧
      borderRank A ≤ rank A ∧ ∀ m, Circuit.Computes A m → rank A ≤ 2*m := by
  obtain ⟨c,C,hc,hC,N₀,h⟩ := available.squares.{u}
  refine ⟨c,C,hc,hC,max 1 N₀,?_⟩
  intro K _ N hn A P
  refine ⟨square_limit K (le_max_left _ _ |>.trans hn),?_⟩
  unfold P
  rw [omega_eq K]
  exact (h (K:=K)).1 N ((le_max_right ..).trans hn)

end Manuscript

namespace Circuit
open Polynomial

abbrev Inputs (K : Type u) [Field K] (I : Format) := MvPolynomial (I.X ⊕ I.Y) K

/-- Straight-line circuits on formal polynomials. Registers may be reused
by any subsequent gate. Scalar operations and additions are free. -/
inductive Program (K : Type u) [Field K] (I : Format) :
    ℕ → Set (Inputs K I) → Prop
  | start : Program K I 0 (Set.range MvPolynomial.C ∪ Set.range MvPolynomial.X)
  | add {n S p q} : Program K I n S → p ∈ S → q ∈ S →
      Program K I n (insert (p+q) S)
  | scale {n S p} (a : K) : Program K I n S → p ∈ S →
      Program K I n (insert (MvPolynomial.C a * p) S)
  | mul {n S p q} : Program K I n S → p ∈ S → q ∈ S →
      Program K I (n+1) (insert (p*q) S)

variable {I : Format} {n : ℕ} {S : Set (Inputs F I)}

def mark (p : Inputs F I) : Register F I := fun i j =>
  MvPolynomial.eval₂Hom (C.comp C)
    (Sum.elim (fun x => C (C (point x i)*X)) (fun y => C (C (point y j))*X)) p

theorem initial :
    mark '' (Set.range MvPolynomial.C ∪ Set.range MvPolynomial.X) =
      {p | Input F I p} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p,(⟨c,rfl⟩|⟨x|y,rfl⟩),rfl⟩
    · unfold mark
      simpa only [MvPolynomial.eval₂Hom_C,RingHom.comp_apply] using
        Input.scalar (I:=I) c
    · unfold mark
      simpa only [MvPolynomial.eval₂Hom_X',Sum.elim_inl] using Input.first (K:=F) (I:=I) x
    · unfold mark
      simpa only [MvPolynomial.eval₂Hom_X',Sum.elim_inr] using Input.second (K:=F) (I:=I) y
  · intro hp
    change Input F I p at hp
    cases hp with
    | scalar c =>
        refine ⟨_,Or.inl (Set.mem_range_self c),?_⟩
        funext i j; simp only [mark,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    | first x =>
        refine ⟨_,Or.inr (Set.mem_range_self (.inl x)),?_⟩
        funext i j; simp only [mark,MvPolynomial.eval₂Hom_X',Sum.elim_inl]
    | second y =>
        refine ⟨_,Or.inr (Set.mem_range_self (.inr y)),?_⟩
        funext i j; simp only [mark,MvPolynomial.eval₂Hom_X',Sum.elim_inr]

theorem Program.marked (h : Program F I n S) : Available F I n (mark '' S) := by
  induction h with
  | start => rw [initial]; exact .start
  | @add _ _ p q _ hp hq ih =>
    rw [Set.image_insert_eq, show mark (p+q) = mark p + mark q by
      funext i j; simp only [mark,map_add,Pi.add_apply]]
    exact .add ih (Set.mem_image_of_mem mark hp) (Set.mem_image_of_mem mark hq)
  | @scale _ _ p c _ hp ih =>
    rw [Set.image_insert_eq, show mark (MvPolynomial.C c * p) =
        fun i j => C (C c) * mark p i j by
      funext i j; simp only [mark,map_mul,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]]
    exact .scale c ih (Set.mem_image_of_mem mark hp)
  | @mul _ _ p q _ hp hq ih =>
    rw [Set.image_insert_eq, show mark (p*q) = mark p * mark q by
      funext i j; simp only [mark,map_mul,Pi.mul_apply]]
    exact .mul ih (Set.mem_image_of_mem mark hp) (Set.mem_image_of_mem mark hq)

def output (A : Tensor F) (z : A.shape.Z) : Inputs F A.shape :=
  ∑ x, ∑ y, MvPolynomial.C (A.val x y z) *
    MvPolynomial.X (.inl x) * MvPolynomial.X (.inr y)

def Formal (A : Tensor F) (n : ℕ) : Prop :=
  ∃ S, Program F A.shape n S ∧ ∀ z, output A z ∈ S

theorem Formal.computes {A : Tensor F} (h : Formal A n) : Computes A n := by
  obtain ⟨S,hS,q⟩ := h
  refine ⟨_,hS.marked,?_⟩
  intro z
  refine ⟨output A z,q z,?_⟩
  funext i j
  simp [output,mark,map_sum,apply_ite,point,ite_mul,Polynomial.C_mul]

/-- Every ordinary output polynomial must occur in the same final set of registers. -/
def Multiplies (K : Type u) [Field K] (N n : ℕ) :=
  ∃ S, Program K (square K N).shape n S ∧ ∀ i j : Fin N,
    (∑ k : Fin N, MvPolynomial.X (.inl (i,k)) * MvPolynomial.X (.inr (k,j))) ∈ S

theorem Multiplies.formal {N : ℕ} (h : Multiplies F N n) : Formal (square F N) n := by
  obtain ⟨S,p,g⟩ := h
  refine ⟨S,p,?_⟩
  rintro ⟨i,j⟩
  change output (mm F N N N) (i,j) ∈ S
  simp only [output,mm,Fintype.sum_prod_type]
  simpa [ite_and,apply_ite,ite_mul,Finset.sum_ite] using g i j

end Circuit

theorem Manuscript.multiplications :
    ∃ c : ℝ, 1/11550 < c ∧ ∃ N₀ : ℕ, ∀ {K : Type u} [Field K] {N n : ℕ},
      N₀ ≤ N → Circuit.Multiplies K N n → (N:ℝ)^omega K * (log N)^c ≤ 2*n := by
  obtain ⟨c,_,hc,_,N₀,b⟩ := Manuscript.separation.{u}
  refine ⟨c,hc,N₀,?_⟩
  intro K _ N n hn h
  obtain ⟨_,lo,_,e,cost⟩ := b (K:=K) N hn
  exact lo.trans (by exact_mod_cast e.trans (cost n h.formal.computes))


end BorderRank
