import BorderRank.SteeringInflate

/-!
Inflation in a bivariate degree interval.  The height of an index may
already use a floor in one coordinate. Superadditivity of that height
is enough for the coefficient tests to survive the upper cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Polynomial ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {k G K : ℕ}

structure Height where
  deg : ℕ → ℕ → ℕ
  mono : ∀ {a b c}, a ≤ b → deg a c ≤ deg b c
  super : ∀ a b c d, deg a b + deg c d ≤ deg (a+c) (b+d)
  cap : ℕ → ℕ
  fits : ∀ {a b n}, deg a b < n → a < cap n ∧ b < cap n

namespace Height
variable (f : Height)

abbrev Rect (G K : ℕ) :=
  {w : Fin (f.cap (K+G)) × Fin (f.cap (K+G)) //
    K ≤ f.deg w.1.val w.2.val ∧ f.deg w.1.val w.2.val < K+G}

variable {f}

def a (w : f.Rect G K) := w.val.1.val
def b (w : f.Rect G K) := w.val.2.val

variable (f)

@[reducible] def slab (F : Type u) [Field F] (G K : ℕ) : Tensor F where
  L := f.Rect G 0
  M := f.Rect G K
  R := f.Rect G K
  val x y z := if a x+a y=a z ∧ b x+b y=b z then 1 else 0

def entry (i j : ℕ) (h : K ≤ f.deg i j ∧ f.deg i j < K+G) : f.Rect G K :=
  ⟨(⟨i,(f.fits h.2).1⟩, ⟨j,(f.fits h.2).2⟩),h⟩

def vector (F : Type u) [Field F] (G K i j : ℕ) : f.Rect G K → F[X] :=
  if h : K ≤ f.deg i j ∧ f.deg i j < K+G then pt (f.entry i j h) else fun _ => 0

theorem forms (F : Type u) [Field F] {i j l x y z : ℕ}
    (hm : K ≤ f.deg j y) (hr : f.deg l z < K+G) :
    (f.slab F G K).form (f.vector F G 0 i x) (f.vector F G K j y) (f.vector F G K l z) =
      if i+j=l then C (if x+y=z then 1 else 0) else 0 := by
  have ok (h : i+j=l ∧ x+y=z) :
      (0 ≤ f.deg i x ∧ f.deg i x < 0+G) ∧
      (K ≤ f.deg j y ∧ f.deg j y < K+G) ∧ (K ≤ f.deg l z ∧ f.deg l z < K+G) := by
    have hs := f.super i x j y
    rw [h.1,h.2] at hs
    omega
  by_cases h : i+j=l ∧ x+y=z
  · obtain ⟨hl,hm,hr⟩ := ok h
    unfold vector
    rw [dite_eq_left hl,dite_eq_left hm,dite_eq_left hr]
    erw [Tensor.at_pt]
    simp [entry,a,b,h.1,h.2]
  · have hs : (if i+j=l then C (if x+y=z then (1:F) else 0) else 0) = 0 := by
      split_ifs <;> simp
      tauto
    rw [hs]
    unfold vector
    split
    · split
      · split
        · erw [Tensor.at_pt]
          simp [entry,a,b,h]
        · simp [Tensor.form]
      · simp [Tensor.form]
    · simp [Tensor.form]

theorem stretch [Infinite F] {T : Tensor F} (hk : 0 < k)
    (u : T.L → ℕ) (v : T.M → ℕ) (w : T.R → ℕ)
    (x : T.L → ℕ) (y : T.M → ℕ) (z : T.R → ℕ)
    (hy : ∀ t, K ≤ f.deg (v t/k) (y t))
    (hz : ∀ t, f.deg (w t/k) (z t) < K+G)
    (val : ∀ i j t, T.val i j t =
       if u i+v j=w t ∧ x i+y j=z t then 1 else 0) :
    Deg ((diag F k).prod (f.slab F G K)) T := by
  refine Jets.inflate hk u v w (fun i a => f.vector F G 0 a (x i))
    (fun i a => f.vector F G K a (y i)) (fun i a => f.vector F G K a (z i))
    (fun i j t => if x i+y j=z t then 1 else 0) ?_ ?_
  · intro i j t a b c _ hb hc
    exact f.forms F ((hy j).trans (f.mono hb)) ((f.mono hc).trans_lt (hz t))
  · intro i j t
    rw [val,ite_and]

end Height
end BorderRank.Steering
