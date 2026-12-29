import BorderRank.TripodSemiPower

/-! # Spectral prices with the first coordinate shared -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Semidirect
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u
variable {K : Type u} [Field K] {I J L : Format} {h : Arms}

namespace Spectrum

def xy (s : Spectrum K) : Spectrum K where
  f T := s.f T.xy
  nonneg T := s.nonneg _
  diag n := by
    have e : (unitTensor K n).xy = unitTensor K n := by
      apply congrArg (Tensor.mk (unitTensor K n).shape)
      funext i j k
      split_ifs <;> grind
    rw [e,s.diag]
  sum A B := by
    have e : (A.sum B).xy = A.xy.sum B.xy := by
      apply congrArg (Tensor.mk (A.sum B).shape.xy)
      funext i j k
      cases i <;> cases j <;> cases k <;> rfl
    rw [e,s.sum]
  mul A B := s.mul A.xy B.xy
  restrict A I f := by
    have e : (⟨I,f.act A.val⟩ : Tensor K).xy = ⟨I.xy,f.xy.act A.xy.val⟩ := by
      apply congrArg (Tensor.mk I.xy)
      funext i j k
      exact (f.act_xy A.val i j k).symm
    rw [e]
    exact s.restrict A.xy f.xy
  closed I t := by
    intro v hv
    apply s.closed I.xy t (fun i j k => v j i k)
    intro p hp hzero
    exact hv _ (hp.subst (fun _ _ _ => Test.coord ..)) (fun w hw => hzero _ hw)

def yz (s : Spectrum K) : Spectrum K where
  f T := s.f T.yz
  nonneg T := s.nonneg _
  diag n := by
    have e : (unitTensor K n).yz = unitTensor K n := by
      apply congrArg (Tensor.mk (unitTensor K n).shape)
      funext i j k
      split_ifs <;> grind
    rw [e,s.diag]
  sum A B := by
    have e : (A.sum B).yz = A.yz.sum B.yz := by
      apply congrArg (Tensor.mk (A.sum B).shape.yz)
      funext i j k
      cases i <;> cases j <;> cases k <;> rfl
    rw [e,s.sum]
  mul A B := s.mul A.yz B.yz
  restrict A I f := by
    have e : (⟨I,f.act A.val⟩ : Tensor K).yz = ⟨I.yz,f.yz.act A.yz.val⟩ := by
      apply congrArg (Tensor.mk I.yz)
      funext i j k
      exact (f.act_yz A.val i j k).symm
    rw [e]
    exact s.restrict A.yz f.yz
  closed I t := by
    intro v hv
    apply s.closed I.yz t (fun i j k => v i k j)
    intro p hp hzero
    exact hv _ (hp.subst (fun _ _ _ => Test.coord ..)) (fun w hw => hzero _ hw)

end Spectrum

namespace Tripod.Semidirect

theorem priceY (s : Contact K h) (n : ℕ) :
    s.toSpectrum.xy.f (wire K n) = (n:ℝ)^(h.X+h.Z) := by
  rw [← s.xz]
  change s.f (wire K n).xy = s.f (mm K n 1 1)
  apply le_antisymm <;> apply s.mono <;> refine Deg.select Prod.swap id Prod.swap ?_ <;>
    intro i j k <;> simp [wire,Tensor.xy,mm] <;> split_ifs <;> grind

theorem priceZ (s : Contact K h) (n : ℕ) :
    s.toSpectrum.yz.xy.f (wire K n) = (n:ℝ)^(h.X+h.Y) := by
  rw [← s.xy]
  change s.f (wire K n).xy.yz = s.f (mm K 1 n 1)
  apply le_antisymm <;> apply s.mono <;> refine Deg.select id Prod.swap id ?_ <;>
    intro i j k <;> simp [wire,Tensor.yz,Tensor.xy,mm] <;> split_ifs <;> grind

theorem combine_xy (E : Place I L) (F : Place J L) (x : Coeff K I) (y : Coeff K J) :
    combine E.xy F.xy (fun i j k => x j i k) (fun i j k => y j i k) =
      (combine E F x y).xy := by
  apply congrArg (Tensor.mk L.xy)
  funext i j k
  exact congrArg₂ (· + ·) ((E.maps K).act_xy x i j k) ((F.maps K).act_xy y i j k)

theorem combine_yz (E : Place I L) (F : Place J L) (x : Coeff K I) (y : Coeff K J) :
    combine E.yz F.yz (fun i j k => x i k j) (fun i j k => y i k j) =
      (combine E F x y).yz := by
  apply congrArg (Tensor.mk L.yz)
  funext i j k
  exact congrArg₂ (· + ·) ((E.maps K).act_yz x i j k) ((F.maps K).act_yz y i j k)

end Tripod.Semidirect
end BorderRank
