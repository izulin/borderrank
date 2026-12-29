import BorderRank.Center
import OAI.LinearAlgebra.MatrixExponent.Spectral.Wire

/-! Three named sites, in the order of the coordinate legs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Bridge
open OAI.LinearAlgebra.MatrixExponent
open scoped Classical
variable {K : Type} [Field K]

def leg (I : Format) : Fin 3 → Type
  | 0 => I.X
  | 1 => I.Y
  | 2 => I.Z

instance fleg (I : Format) : ∀ i, Fintype (leg I i)
  | 0 => I.fx
  | 1 => I.fy
  | 2 => I.fz

def raw (T : Tensor K) : Spectral.Raw K (Fin 3) :=
  Spectral.Raw.ofTable (leg T.shape) (fun x => T.val (x 0) (x 1) (x 2))

def tensor (T : Tensor K) : Spectral.Tensor K (Fin 3) :=
  Spectral.Tensor.ofRaw (raw T)

theorem raw_coeff (T : Tensor K) (x : ∀ i, (raw T).leg i) :
    (raw T).coeff x = T.val (x 0) (x 1) (x 2) := Spectral.Raw.coeff_ofTable ..

def marks (h : Tripod.Arms) : Fin 3 → ℝ := ![h.X,h.Y,h.Z]

theorem marks_pos (h : Tripod.Arms) (i : Fin 3) : 0 < marks h i := by
  fin_cases i
  · exact h.Xpos
  · exact h.Ypos
  · exact h.Zpos

end BorderRank.Bridge
