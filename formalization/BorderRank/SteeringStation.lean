import BorderRank.SteeringRelease
import BorderRank.SteeringRanks
import BorderRank.SteeringLengthen
import BorderRank.SteeringDyadic
import Mathlib.Tactic.FinCases

/-!
The tensor held at a state of Appendix F. Each input of the main
polynomial and its output carries a separate copy of the auxiliary
multiplication with its own reader wire. The three auxiliaries are
oriented cyclically, regardless of which leg currently holds the output.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {H K J W p : ℕ}

abbrev Sizes := Fin 3 → ℕ

def rotate (v : Sizes) : Sizes := fun i => v (i+1)
def back (o : Fin 3) := o+2

theorem rotated (v : Sizes) : rotate (rotate (rotate v)) = v := by
  funext i; fin_cases i <;> rfl

def deck (A B D : Tensor F) := A.prod (B.cycle.cycle.prod D.cycle)

theorem rotate_deck (A B D : Tensor F) :
    Deg (deck A B D).cycle (deck B D A) := by
  refine Deg.select (fun t => (t.2.2,t.1,t.2.1)) (fun t => (t.2.2,t.1,t.2.1))
      (fun t => (t.2.2,t.1,t.2.1)) ?_
  intro i j k
  simp only [deck,Tensor.prod,Tensor.cycle]
  ring

theorem unrotate_deck (A B D : Tensor F) :
    Deg (deck B D A) (deck A B D).cycle := by
  refine Deg.select (fun t => (t.2.1,t.2.2,t.1)) (fun t => (t.2.1,t.2.2,t.1))
      (fun t => (t.2.1,t.2.2,t.1)) ?_
  intro i j k
  simp only [deck,Tensor.prod,Tensor.cycle]
  ring

def card (F : Type u) [Field F] (H K W : ℕ) := wired W (aux F H K)

def poly (F : Type u) [Field F] (a : Sizes) (o : Fin 3) : Tensor F :=
  if o=0 then (convolution F (a 1) (a 2)).cycle.cycle
  else if o=1 then (convolution F (a 2) (a 0)).cycle
  else convolution F (a 0) (a 1)

def station (F : Type u) [Field F] (a w : Sizes) (o : Fin 3) (H K : ℕ) :=
  (poly F a o).prod (deck (card F H K (w 0)) (card F H K (w 1)) (card F H K (w 2)))

theorem rotate_poly (F : Type u) [Field F] (a : Sizes) (o : Fin 3) :
    (poly F a o).cycle = poly F (rotate a) (back o) := by
  fin_cases o <;> rfl

theorem rotate_station (F : Type u) [Field F] (a w : Sizes) (o : Fin 3) (H K : ℕ) :
    Deg (station F a w o H K).cycle (station F (rotate a) (rotate w) (back o) H K) := by
  change Deg ((poly F a o).cycle.prod (deck _ _ _).cycle) _
  rw [rotate_poly]
  exact (Deg.refl _).prod (rotate_deck ..)

theorem unrotate_station (F : Type u) [Field F] (a w : Sizes) (o : Fin 3) (H K : ℕ) :
    Deg (station F (rotate a) (rotate w) (back o) H K) (station F a w o H K).cycle := by
  change Deg _ ((poly F a o).cycle.prod (deck _ _ _).cycle)
  rw [rotate_poly]
  exact (Deg.refl _).prod (unrotate_deck ..)

theorem diag_rot (F : Type u) [Field F] (J : ℕ) : Deg (diag F J) (diag F J).cycle :=
  diag_cycle F J

theorem diag_unrot (F : Type u) [Field F] (J : ℕ) : Deg (diag F J).cycle (diag F J) := by
  refine Deg.select id id id ?_
  intro x y z
  dsimp only [diag,Tensor.cycle,id]
  split_ifs <;> grind

theorem rotate_copies (F : Type u) [Field F] (a w : Sizes) (o : Fin 3) (J H K : ℕ) :
    Deg (copies J (station F a w o H K)).cycle
      (copies J (station F (rotate a) (rotate w) (back o) H K)) :=
  (diag_unrot F J).prod (rotate_station ..)

theorem unrotate_copies (F : Type u) [Field F] (a w : Sizes) (o : Fin 3) (J H K : ℕ) :
    Deg (copies J (station F (rotate a) (rotate w) (back o) H K))
      (copies J (station F a w o H K)).cycle :=
  (diag_rot F J).prod (unrotate_station ..)

/-- Shift the retained reader degrees by d and crop the held degrees. -/
theorem crop_interval (F : Type u) [Field F] {H G K d : ℕ} (h : G+d ≤ H) :
    Deg (aux F H K) (aux F G (K+d)) := by
  let l (x : Band G 0) := point (H:=H) (K:=0) (excess x) (xpos x)
    (by have := excess_lt x; omega) (xpos_le x)
  let r (x : Band G (K+d)) := point (H:=H) (K:=K) (excess x+d) (xpos x)
    (by have := excess_lt x; omega) (by have := xpos_le x; omega)
  refine Deg.select l r r ?_
  intro x y z
  dsimp only [aux,l,r,point,excess,xpos]
  simp only [← Nat.add_assoc,Nat.add_right_cancel_iff]
  rfl

theorem crop_card (F : Type u) [Field F] {H G K d W V : ℕ} (h : G+d ≤ H) (w : V ≤ W) :
    Deg (card F H K W) (card F G (K+d) V) :=
  (wire_le _ w).trans ((Deg.refl _).prod (crop_interval F h))

theorem crop_station (F : Type u) [Field F] {H G K d : ℕ} {w v a a' : Sizes} {o : Fin 3}
    (h : G+d ≤ H) (hw : ∀ i, v i ≤ w i) (hp : Deg (poly F a o) (poly F a' o)) :
    Deg (station F a w o H K) (station F a' v o G (K+d)) :=
  hp.prod ((crop_card F h (hw 0)).prod
    ((crop_card F h (hw 1)).cycle.cycle.prod (crop_card F h (hw 2)).cycle))

theorem crop_conv (F : Type u) [Field F] {a b c d : ℕ} (h : c ≤ a) (g : d ≤ b) :
    Deg (convolution F a b) (convolution F c d) := by
  refine Deg.select (Fin.castLE h) (Fin.castLE g) (Fin.castLE (by omega)) ?_
  intro i j k; rfl

theorem crop_poly (F : Type u) [Field F] {a a' : Sizes} (o : Fin 3)
    (h : ∀ i, i ≠ o → a' i ≤ a i) : Deg (poly F a o) (poly F a' o) := by
  fin_cases o
  · exact (crop_conv F (h 1 (by decide)) (h 2 (by decide))).cycle.cycle
  · exact (crop_conv F (h 2 (by decide)) (h 0 (by decide))).cycle
  · exact crop_conv F (h 0 (by decide)) (h 1 (by decide))

theorem trim (F : Type u) [Field F] {H K : ℕ} {a a' w v : Sizes} (o : Fin 3)
    (h : ∀ i, i ≠ o → a' i ≤ a i) (hw : ∀ i, v i ≤ w i) :
    Deg (station F a w o H K) (station F a' v o H K) :=
  crop_station F (d:=0) le_rfl hw (crop_poly F o h)

end BorderRank.Steering
