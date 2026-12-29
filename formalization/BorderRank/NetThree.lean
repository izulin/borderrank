import BorderRank.NetChart
import BorderRank.BridgeProduct

/-! Ordinary coordinate tensors as arrays on three named sites. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent
open scoped Classical
variable {P K : Type} [Field K]

abbrev Triple (I : Format) := I.X × I.Y × I.Z

def three (I : Format) (p : Fin 3 → P) : Chart P (Triple I) where
  I := Fin 3
  leg := Bridge.leg I
  pos := p
  read := (Bridge.asTriple I).symm

def flat (T : Tensor K) (x : Triple T.shape) := T.val x.1 x.2.1 x.2.2

theorem repr_three (T : Tensor K) (p : Fin 3 → P) :
    (three T.shape p).repr (flat T) = Bridge.raw T := rfl

variable {I : Format} {p : Fin 3 → P} {x y : Triple I}

theorem seeX (e : (three I p).sees (p 0) x y) : x.1 = y.1 := e (0 : Fin 3) rfl
theorem seeY (e : (three I p).sees (p 1) x y) : x.2.1 = y.2.1 := e (1 : Fin 3) rfl
theorem seeZ (e : (three I p).sees (p 2) x y) : x.2.2 = y.2.2 := e (2 : Fin 3) rfl

theorem seeOne {α : Type} [Fintype α] {v : P} {x y : α}
    (e : (Chart.one v α).sees v x y) : x = y := e () rfl

end BorderRank.Net
