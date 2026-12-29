import BorderRank.Spectral
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Using the three flattening ranks as leg dimensions

On each leg choose coordinates on the column space of the flattening and
extend the coordinate map to the ambient space. Decoding after encoding fixes
each column of that flattening. The three maps act on different legs, so all
three compressions hold at once, including in dimension zero.
-/
noncomputable section
namespace BorderRank.Tensor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u
variable {K : Type u} [Field K]

private theorem project {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ K) :
    ∃ (e : Matrix (Fin M.rank) ι K) (d : Matrix ι (Fin M.rank) K),
      ∀ i j, (∑ b, (∑ a, d i a * e a b) * M b j) = M i j := by
  let U := LinearMap.range M.mulVecLin
  let c : U ≃ₗ[K] Fin M.rank → K := (Module.finBasis K U).equivFun
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let e := c.toLinearMap.comp p
  let d := U.subtype.comp c.symm.toLinearMap
  have fix (x : U) : d (e x.val) = x.val := by
    have h : p x.val = x := LinearMap.congr_fun hp x
    change (c.symm (c (p x.val))).val = x.val
    rw [h, c.symm_apply_apply]
  let E := LinearMap.toMatrix' e
  let D := LinearMap.toMatrix' d
  have hd : (D * E) * M = M := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    unfold D E
    rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact fix ⟨M.mulVecLin x,x,rfl⟩
  exact ⟨E,D,fun i j => congrArg (fun T : Matrix ι κ K => T i j) hd⟩

variable (A : Tensor K)

def flatX : Matrix A.shape.X (A.shape.Y × A.shape.Z) K :=
  Matrix.of fun i jk => A.val i jk.1 jk.2

def flatY : Matrix A.shape.Y (A.shape.X × A.shape.Z) K :=
  Matrix.of fun j ik => A.val ik.1 j ik.2

def flatZ : Matrix A.shape.Z (A.shape.X × A.shape.Y) K :=
  Matrix.of fun k ij => A.val ij.1 ij.2 k

def conciseShape : Format := ⟨Fin A.flatX.rank, Fin A.flatY.rank, Fin A.flatZ.rank⟩

theorem reduce_legs :
    ∃ (e : Maps K A.shape A.conciseShape) (d : Maps K A.conciseShape A.shape),
      d.act (e.act A.val) = A.val := by
  obtain ⟨ex,dx,hx⟩ := project A.flatX
  obtain ⟨ey,dy,hy⟩ := project A.flatY
  obtain ⟨ez,dz,hz⟩ := project A.flatZ
  refine ⟨⟨ex,ey,ez⟩, ⟨dx,dy,dz⟩, ?_⟩
  rw [← Maps.act_comp]
  funext i j k
  simp only [Maps.act, Maps.comp]
  calc
    _ = ∑ b, (∑ a, dx i a * ex a b) * A.val b j k := by
      refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
      refine Eq.trans ?_ (hy j (b,k))
      exact Finset.sum_congr rfl fun c _ => congrArg (_ * ·) (hz k (b,c))
    _ = _ := hx i (j,k)

theorem concise :
    ∃ B : Tensor K,
      Fintype.card B.shape.X = A.flatX.rank ∧ Fintype.card B.shape.Y = A.flatY.rank ∧
      Fintype.card B.shape.Z = A.flatZ.rank ∧ A ⊵ B ∧ B ⊵ A ∧
      ∀ s : Spectrum K, s.f A = s.f B := by
  obtain ⟨e,d,h⟩ := A.reduce_legs
  let B : Tensor K := ⟨A.conciseShape,e.act A.val⟩
  have h₁ : A ⊵ B := Deg.exactImage e rfl
  have h₂ : B ⊵ A := Deg.exactImage d h
  exact ⟨B, Fintype.card_fin _, Fintype.card_fin _, Fintype.card_fin _, h₁, h₂,
    fun s => le_antisymm (s.mono h₂) (s.mono h₁)⟩

theorem contact_bound {h : Tripod.Arms} (s : Contact K h) :
    s.f A ≤ (A.flatX.rank : ℝ) ^ h.X * (A.flatY.rank : ℝ) ^ h.Y * (A.flatZ.rank : ℝ) ^ h.Z := by
  obtain ⟨B,hx,hy,hz,_,_,p⟩ := A.concise
  rw [p s.toSpectrum]
  simpa only [center,hx,hy,hz] using s.bound B

end BorderRank.Tensor
