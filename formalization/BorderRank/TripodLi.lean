import BorderRank.TripodSemiRotate

/-! # Li's semidirect sum inequality, Theorem 2.8, for the contact spectra -/
noncomputable section
namespace BorderRank
open Tripod Tripod.Semidirect Finset Real
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {I J L : Format} {h : Arms}

namespace Tripod.Semidirect
variable {w : ℝ}

theorem at_image (E : Place I L) (x : Coeff K I) (i j k) :
    (E.maps K).act x (E.x i) (E.y j) (E.z k) = x i j k := by
  simp [Maps.act,Place.maps,point,ite_mul]

theorem off_y (E : Place I L) (x : Coeff K I) (j : L.Y) (h : ∀ b, E.y b ≠ j)
    (i : L.X) (k : L.Z) : (E.maps K).act x i j k = 0 := by
  simp [Maps.act,Place.maps,point,h]

theorem off_z (E : Place I L) (x : Coeff K I) (k : L.Z) (h : ∀ b, E.z b ≠ k)
    (i : L.X) (j : L.Y) : (E.maps K).act x i j k = 0 := by
  simp [Maps.act,Place.maps,point,h]

def side (A B : Tensor K) : Bool → Tensor K
  | true => A
  | false => B

def pair (E : Place I L) (F : Place J L) (x : Coeff K I) (y : Coeff K J)
    (hy : ∀ a b, E.y a ≠ F.y b) (hz : ∀ a b, E.z a ≠ F.z b) :
    Rows (combine E F x y) (side ⟨I,x⟩ ⟨J,y⟩) where
  x
    | true => E.x
    | false => F.x
  y
    | true => E.y
    | false => F.y
  z
    | true => E.z
    | false => F.z
  block := by
    rintro (_|_) a b c
    · change (E.maps K).act x (F.x a) (F.y b) (F.z c) +
          (F.maps K).act y (F.x a) (F.y b) (F.z c) = _
      erw [off_y E x (F.y b) (fun t => hy t b),at_image,zero_add]
      rfl
    change (E.maps K).act x (E.x a) (E.y b) (E.z c) +
        (F.maps K).act y (E.x a) (E.y b) (E.z c) = _
    erw [off_y F y (E.y b) (fun t => (hy b t).symm),at_image,add_zero]
    rfl
  apart := by
    rintro (_|_) (_|_) ne i b c
    · exact False.elim (ne rfl)
    · change (E.maps K).act x i (F.y b) (E.z c) + (F.maps K).act y i (F.y b) (E.z c) = 0
      erw [off_y E x (F.y b) (fun u => hy u b),off_z F y (E.z c) (fun v => (hz c v).symm),add_zero]
    · change (E.maps K).act x i (E.y b) (F.z c) + (F.maps K).act y i (E.y b) (F.z c) = 0
      erw [off_z E x (F.z c) (fun v => hz v c),off_y F y (E.y b) (fun u => (hy b u).symm),add_zero]
    exact False.elim (ne rfl)

theorem first [Infinite K] (s : Spectrum K) (hw : 0 < w)
    (wire_cost : ∀ n, s.f (wire K n) = (n:ℝ)^w)
    (E : Place I L) (F : Place J L) (x : Coeff K I) (y : Coeff K J)
    (hy : ∀ a b, E.y a ≠ F.y b) (hz : ∀ a b, E.z a ≠ F.z b) :
    s.f ⟨I,x⟩ ^ (1/w) + s.f ⟨J,y⟩ ^ (1/w) ≤ s.f (combine E F x y) ^ (1/w) :=
  binary s hw wire_cost (pair E F x y hy hz)

end Tripod.Semidirect

theorem Contact.semidirect [Infinite K] (s : Contact K h) (i : Fin 3) : s.Li i := by
  intro I J L E F hy x y
  have pos := opposite_pos h i
  fin_cases i
  · exact Semidirect.first s.toSpectrum pos s.yz E F x y
      (hy.2.1 (by decide)) (hy.2.2 (by decide))
  · have e := Semidirect.first s.toSpectrum.xy pos (priceY s) E.xy F.xy
      (fun i j k => x j i k) (fun i j k => y j i k)
      (hy.1 (by decide)) (hy.2.2 (by decide))
    rw [combine_xy] at e
    exact e
  have e := Semidirect.first s.toSpectrum.yz.xy pos (priceZ s) E.yz.xy F.yz.xy
    (fun i j k => x j k i) (fun i j k => y j k i)
    (hy.1 (by decide)) (hy.2.1 (by decide))
  rw [combine_xy E.yz F.yz (fun i j k => x i k j) (fun i j k => y i k j), combine_yz] at e
  exact e

end BorderRank
