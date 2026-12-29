import BorderRank.NetArm
import BorderRank.BridgeAtlas

/-! Sending a name and an intermediate linear message along one arm. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Finset Real Tripod.Moving
open scoped Classical
variable {α β K : Type} [Field K]
    {U : Prices.Atlas K Twig} {A : Chart Twig α} {D : Chart Twig β}
    {S V M : Type} [Fintype M] {J R : ℕ}

def place (i : Fin 3) (g a : ℝ) (inside : Bool) : Twig := ⟨i,g*distance a inside⟩

theorem on_arm (i : Fin 3) {g a : ℝ} (pg : 0 < g) (pa : 0 < a) (ha : a ≤ 1)
    (M : Type) [Fintype M] (u : Bool) (J : ℕ) :
    armCost Twig.origin ⟨i,g*a⟩ ⟨i,g⟩ M J u = send M g a u J / log 2 := by
  have d : dist (⟨i,g*a⟩ : Twig) ⟨i,g⟩ = (1-a)*g := by
    simp only [Twig.dist_eq,Twig.radius,ite_true,max_eq_left pg.le,
      max_eq_left (mul_pos pg pa).le]
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right pg.le ha))]
    ring
  unfold armCost
  rw [d,Twig.origin_dist]
  unfold Twig.radius
  rw [max_eq_left (mul_pos pg pa).le]
  cases u <;> simp [send,logb] <;> ring

theorem arm_tip (i : Fin 3) {g a : ℝ} (pg : 0 < g) (pa : 0 < a) (ha : a ≤ 1)
    (j : α → Fin J) (t : α → S → Fin R) (v : β → V)
    (hj : ∀ x y, A.sees Twig.origin x y → j x = j y)
    (hv : ∀ x y, D.sees ⟨i,g⟩ x y → v x = v y)
    {inside : S → Bool} {full : Bool} {F : Fin J → (S → Fin R) → V → K}
    (ht : ∀ x y s, A.sees (place i g a (inside s)) x y → t x s = t y s)
    (h : Local M inside full F) :
    Relay U A D (fun x y => F (j y) (t y) (v x)) (send M g a full J/log 2) := by
  rw [← on_arm i pg pa ha]
  apply arm _ _ _ _ _ _ hj hv _ _ h
  · intro x y e s hs
    apply ht
    simpa [place,distance,hs] using e
  intro x y e s hs
  apply ht
  simpa [place,distance,hs] using e

end BorderRank.Net
