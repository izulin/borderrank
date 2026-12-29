import BorderRank.NetFanout
import BorderRank.NetFactors
import BorderRank.NetLabel

/-! # Locality of the two kernels

We express an equality of arrays as a product of local equalities, one
for each open coordinate and each arm. This includes the empty product. -/
noncomputable section
namespace BorderRank.Net.Fan
open Tripod Tripod.Cycle Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {K R T α β X Y Z : Type} [Field K] {d : R → ℕ}
  {I H : Format} {A : Chart T α} {D : Chart T β}

theorem point3 (a b : X × Y × Z) :
    (point a b:K) = point a.1 b.1 * point a.2.1 b.2.1 * point a.2.2 b.2.2 := by
  simp only [point,Prod.ext_iff]
  split_ifs <;> simp_all

theorem point_names [Fintype R] (a b : Labels d) :
    (point a b:K) = ∏ i, point (a i) (b i) := by
  by_cases h : b=a
  · simp [point,h]
  rw [point,ite_eq_right h]
  apply Eq.symm
  rw [funext_iff] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (mem_univ i) (by simp [point,hi])

def Preserves (A : Chart T α) (B : Chart T β) (f : α → β) :=
  ∀ p, ∀ {x y}, A.sees p x y → B.sees p (f x) (f y)

theorem Preserves.left {C : Chart T X} {f : α → β × X} (h : Preserves A (D.join C) f) :
    Preserves A D (fun x => (f x).1) :=
  fun p _ _ v => ((D.visible C).mp (h p v)).1

theorem Preserves.right {C : Chart T X} {f : α → β × X} (h : Preserves A (D.join C) f) :
    Preserves A C (fun x => (f x).2) :=
  fun p _ _ v => ((D.visible C).mp (h p v)).2

theorem self (A : Chart T α) : Preserves A A id := fun _ _ _ e => e

theorem keep {p : Fin 3 → T} (out : β → Triple I) (inn : α → Triple I)
    (ht : Preserves D (three I p) out) (hs : Preserves A (three I p) inn) :
    Factors A D (fun x y => (point (out x) (inn y):K)) := by
  simp only [point3]
  apply Factors.mul
  · apply Factors.mul
    · apply Factors.loc (p 0)
      intro x x' y y' hx hy
      rw [seeX (ht _ hx),seeX (hs _ hy)]
    apply Factors.loc (p 1)
    intro x x' y y' hx hy
    rw [seeY (ht _ hx),seeY (hs _ hy)]
  apply Factors.loc (p 2)
  intro x x' y y' hx hy
  rw [seeZ (ht _ hx),seeZ (hs _ hy)]

theorem keep_slots [Fintype R] {p : R → Fin 3 → T} {q : Fin 3 → T}
    (out : β → ThreeNames d) (inn : α → ThreeNames d)
    (ht : Preserves D (labelAt (fun i => Fin (2^d i)) p q) out)
    (hs : Preserves A (labelAt (fun i => Fin (2^d i)) p q) inn) :
    Factors A D (fun x y => (point (out x) (inn y):K)) := by
  simp only [point3,point_names]
  apply Factors.mul
  · apply Factors.mul
    · apply Factors.prod
      intro i
      apply Factors.loc (p i 0)
      intro x x' y y' hx hy
      rw [see0 (ht _ hx) i rfl,see0 (hs _ hy) i rfl]
    apply Factors.prod
    intro i
    apply Factors.loc (p i 1)
    intro x x' y y' hx hy
    rw [see1 (ht _ hx) i rfl,see1 (hs _ hy) i rfl]
  apply Factors.prod
  intro i
  apply Factors.loc (p i 2)
  intro x x' y y' hx hy
  rw [see2 (ht _ hx) i rfl,see2 (hs _ hy) i rfl]

end BorderRank.Net.Fan
