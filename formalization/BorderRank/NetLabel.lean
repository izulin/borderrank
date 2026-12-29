import BorderRank.NetFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open Finset Filter
open scoped Classical
variable {P K α β γ S T : Type} [Field K]
section
variable (u : S → Type) [Fintype S] [∀ i, Fintype (u i)] (x : S → Fin 3 → P)
def tag : Fin 3 × Option S → Type
  | (_, some i) => u i
  | (_, none) => Unit
instance td : ∀ t, Fintype (tag u t)
  | (_,some i) => inferInstanceAs (Fintype (u i))
  | (_,none) => inferInstanceAs (Fintype Unit)
abbrev Three (α : Type) := α × α × α

def read (z : Three (∀ i, u i)) : ∀ j, tag u j
  | (j,some i) => ![z.1 i,z.2.1 i,z.2.2 i] j
  | (_,none) => ()

def labelAt (p : Fin 3 → P) : Chart P (Three (∀ i, u i)) where
  I := Fin 3 × Option S
  leg := tag u
  pos j := match j.2 with
    | some i => x i j.1
    | none => p j.1
  read := {
    toFun := read u
    invFun := fun q => (fun i => q (0,some i),fun i => q (1,some i),fun i => q (2,some i))
    left_inv := by intro; rfl
    right_inv := by
      intro q;funext j
      rcases j with ⟨i,_|k⟩
      · exact Subsingleton.elim (α:=Unit) _ _
      fin_cases i <;> rfl }

def label [Nonempty P] : Chart P (Three (∀ i, u i)) := labelAt u x (fun _ => Classical.arbitrary _)

variable {u x} {a b : Three (∀ i, u i)}
theorem see0 {q : Fin 3 → P} {p : P} (h : (labelAt u x q).sees p a b)
    (i : S) (e : x i 0 = p) : a.1 i = b.1 i := h (0,some i) e
theorem see1 {q : Fin 3 → P} {p : P} (h : (labelAt u x q).sees p a b)
    (i : S) (e : x i 1 = p) : a.2.1 i = b.2.1 i := h (1,some i) e
theorem see2 {q : Fin 3 → P} {p : P} (h : (labelAt u x q).sees p a b)
    (i : S) (e : x i 2 = p) : a.2.2 i = b.2.2 i := h (2,some i) e

end

end BorderRank.Net
