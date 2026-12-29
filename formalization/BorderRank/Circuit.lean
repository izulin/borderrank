import BorderRank.Thin
import BorderRank.Auxiliary

/-! Ordinary rank and the circuit consequence of Theorem 1.1.

A register is evaluated at every pair of basis vectors, marked by two
independent polynomial indeterminates. The semantics retain polynomial
identities over finite fields. The available registers are shared by
all outputs. Addition and multiplication by a field element are free. -/
noncomputable section
namespace BorderRank
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K]

def rank (A : Tensor K) := Nat.find (show ∃ n, Tripod.Exact A n from ⟨_,exact_expansion A⟩)

theorem rank_le {A : Tensor K} {n : ℕ} (e : Tripod.Exact A n) : rank A ≤ n :=
  Nat.find_min' _ e

theorem br_le_rank (A : Tensor K) : br A ≤ rank A := by
  have h : Tripod.Exact A (rank A) := Nat.find_spec _
  obtain ⟨m,e⟩ := h
  exact br_le (Deg.exactImage m e)

namespace Circuit
variable {I : Format} {m n : ℕ}

abbrev Register (K : Type u) (I : Format) [Field K] := I.X → I.Y → K[X][X]

inductive Input (K : Type u) [Field K] (I : Format) : Register K I → Prop
  | scalar (c : K) : Input K I (fun _ _ => C (C c))
  | first (x : I.X) : Input K I (fun i _ => C (C (point x i) * X))
  | second (y : I.Y) : Input K I (fun _ j => C (C (point y j)) * X)

inductive Available (K : Type u) [Field K] (I : Format) :
    ℕ → Set (Register K I) → Prop
  | start : Available K I 0 {p | Input K I p}
  | add {n S p q} : Available K I n S → p ∈ S → q ∈ S →
      Available K I n (insert (p+q) S)
  | scale {n S p} (a : K) : Available K I n S → p ∈ S →
      Available K I n (insert (fun i j => C (C a)*p i j) S)
  | mul {n S p q} : Available K I n S → p ∈ S → q ∈ S →
      Available K I (n+1) (insert (p*q) S)

/-- The required output equals its bilinear coefficient times XY at
each pair of marked basis vectors. This is necessary for a formal identity. -/
def Computes (A : Tensor K) (n : ℕ) :=
  ∃ S, Available K A.shape n S ∧
    ∀ k : A.shape.Z, (fun i j => C (C (A.val i j k)*X)*X) ∈ S

def Represents (u : Fin m → I.X → K) (v : Fin m → I.Y → K) (p : Register K I) :=
  ∃ (c : K) (x : I.X → K) (y : I.Y → K) (z : Fin m → K),
    ∀ i j, ((p i j).coeff 0).coeff 0 = c ∧ ((p i j).coeff 0).coeff 1 = x i ∧
      ((p i j).coeff 1).coeff 0 = y j ∧
      ((p i j).coeff 1).coeff 1 = ∑ l, u l i * v l j * z l

variable {u : Fin m → I.X → K} {v : Fin m → I.Y → K} {p q : Register K I}

theorem inputs (h : Input K I p) : Represents u v p := by
  cases h with
  | scalar c =>
    exact ⟨c,fun _ => 0,fun _ => 0,fun _ => 0,by intros; simp [coeff_C]⟩
  | first x =>
    exact ⟨0,point x,fun _ => 0,fun _ => 0,by intros; simp [coeff_C,coeff_X]⟩
  | second y =>
    exact ⟨0,fun _ => 0,point y,fun _ => 0,by intros; simp [coeff_C,coeff_X]⟩

theorem Represents.add (hp : Represents u v p) (hq : Represents u v q) :
    Represents u v (p+q) := by
  obtain ⟨a,b,c,d,h⟩ := hp
  obtain ⟨x,y,z,w,k⟩ := hq
  refine ⟨a+x,b+y,c+z,d+w,?_⟩
  intro i j
  simp [h i j,k i j,mul_add,Finset.sum_add_distrib]

theorem Represents.scale (hp : Represents u v p) (a : K) :
    Represents u v (fun i j => C (C a)*p i j) := by
  obtain ⟨x,y,z,w,k⟩ := hp
  refine ⟨a*x,fun i => a*y i,fun j => a*z j,fun l => a*w l,?_⟩
  intro i j
  simp only [coeff_C_mul,k i j, true_and,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def push {α : Type} (a b : α → K) (f : Fin m → α → K) : Fin (m+2) → α → K :=
  Fin.cons a (Fin.cons b f)

theorem Represents.weaken (hp : Represents u v p) (a b : I.X → K) (c d : I.Y → K) :
    Represents (push a b u) (push c d v) p := by
  obtain ⟨x,y,z,w,k⟩ := hp
  refine ⟨x,y,z,Fin.cons 0 (Fin.cons 0 w),?_⟩
  intro i j
  simpa [Fin.sum_univ_succ,push] using k i j

theorem prod1 {R : Type u} [CommRing R] (a b : R[X]) :
    (a*b).coeff 1 = a.coeff 1*b.coeff 0 + a.coeff 0*b.coeff 1 := by
  rw [coeff_mul,show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
  simp [add_comm]

theorem prod0 {R : Type u} [CommRing R] (a b : R[X]) :
    (a*b).coeff 0 = a.coeff 0*b.coeff 0 := by simp [coeff_mul]

theorem Represents.mul (hp : Represents u v p) (hq : Represents u v q) :
    ∃ (a b : I.X → K) (c d : I.Y → K),
      Represents (push a b u) (push c d v) (p*q) := by
  obtain ⟨a,b,c,d,h⟩ := hp
  obtain ⟨x,y,z,w,k⟩ := hq
  refine ⟨b,y,z,c,a*x,fun i => b i*x + a*y i,fun j => c j*x + a*z j,
    Fin.cons 1 (Fin.cons 1 fun l => d l*x+a*w l),?_⟩
  intro i j
  simp only [Pi.mul_apply,prod0,prod1,coeff_add,h i j,k i j,true_and,Fin.sum_univ_succ,
    push,Fin.cons_zero,Fin.cons_succ]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_assoc]
  have e : ∑ l, u l i*(v l j*(a*w l)) = ∑ l, a*(u l i*(v l j*w l)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring


theorem simultaneous {S : Set (Register K I)} (h : Available K I n S) :
    ∃ (a : Fin (2*n) → I.X → K) (b : Fin (2*n) → I.Y → K), ∀ p ∈ S, Represents a b p := by
  induction h with
  | start => exact ⟨0,0,fun _ h => inputs h⟩
  | add _ h g ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨a,b,?_⟩
    rintro t (rfl | ht)
    · exact (e _ h).add (e _ g)
    exact e t ht
  | scale c _ h ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨a,b,?_⟩
    rintro t (rfl | ht)
    · exact (e _ h).scale c
    exact e t ht
  | mul _ h g ih =>
    obtain ⟨a,b,e⟩ := ih
    obtain ⟨x,y,z,w,f⟩ := (e _ h).mul (e _ g)
    rw [Nat.mul_succ]
    refine ⟨push x y a,push z w b,?_⟩
    rintro t (rfl | ht)
    · exact f
    exact (e t ht).weaken _ _ _ _

theorem Computes.rank_bound {A : Tensor K} (h : Computes A n) : rank A ≤ 2*n := by
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨a,b,e⟩ := simultaneous hs
  choose c x y z hz using fun k => e _ (he k)
  apply rank_le
  let f : Maps K (unitTensor K (2*n)).shape A.shape := ⟨fun i l => a l i, fun j l => b l j,z⟩
  refine ⟨f,?_⟩
  funext i j k
  rw [Maps.diagonal (r := 2*n) (A := A) f]
  simpa [f,coeff_C,coeff_X,mul_assoc] using (hz k i j).2.2.2.symm

theorem Computes.border_bound {A : Tensor K} (h : Computes A n) :
    br A ≤ 2*n := (br_le_rank _).trans h.rank_bound

end Circuit
end BorderRank
