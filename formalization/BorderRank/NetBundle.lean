import BorderRank.NetCost
import BorderRank.TripodAtlas
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Arms

/-! Exposed labels occupy their assigned fractions on the three arms. -/
noncomputable section
set_option autoImplicit false
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Tripod
open Tripod.Cycle
variable {K R : Type} [Field K]

abbrev Slots (d : R → ℕ) := Cycle.Labels d × Cycle.Labels d × Cycle.Labels d

def positions (h : Arms) (x y : ℝ) : Fin 3 → Twig :=
  fun i => ⟨i,Bridge.marks h i * (if i = 0 then x else y)⟩

def names [Fintype R] (h : Arms) (d : R → ℕ) (x y : R → ℝ) : Chart Twig (Slots d) :=
  labelAt (fun i => Fin (2^d i)) (fun j => positions h (x j) (y j)) (positions h 1 1)

def bundle [Fintype R] (h : Arms) (d : R → ℕ) (I : Format) (x y : R → ℝ) :=
  (names h d x y).join (three I (positions h 1 1))

def array {d : R → ℕ} (D : Bundle K d) (x : Slots d × Triple D.I) :=
  D.val x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2

end BorderRank.Net
