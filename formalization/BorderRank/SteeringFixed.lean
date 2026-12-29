import BorderRank.SteeringStation

/-! One live split holding leg zero, including all passive auxiliaries. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {a w : Sizes} {H K J b c r P p : ℕ}

def activeLeg (sw : Bool) : Fin 3 := if sw then 2 else 1
def outputLeg (sw : Bool) : Fin 3 := if sw then 1 else 2

theorem read_rev (sw : Bool) : outputLeg (!sw) = activeLeg sw := by cases sw <;> rfl
theorem act_rev (sw : Bool) : activeLeg (!sw) = outputLeg sw := by cases sw <;> rfl

def update (w : Sizes) (i : Fin 3) (n : ℕ) : Sizes := fun j => if j=i then n else w j

theorem plain_read (F : Type u) [Field F] (sw : Bool) (a : Sizes)
    (h : 0 < a 0) :
    Deg (poly F a (outputLeg sw))
        (turn sw (ThinMatmul.Border.plain F (a 0 - 1) (a (activeLeg sw)))) := by
  cases sw
  · change Deg (convolution F (a 0) (a 1)) (ThinMatmul.Border.plain F _ (a 1))
    refine Deg.select (Fin.cast (by omega)) id (Fin.cast (by omega)) ?_
    intro i j k
    simp [add_comm]
  · change Deg (convolution F (a 2) (a 0)).cycle (ThinMatmul.Border.plain F _ (a 2)).mirror
    refine Deg.select (Fin.cast (by omega)) (Fin.cast (by omega)) id ?_
    intro i j k
    rfl

theorem plain_write (F : Type u) [Field F] (sw : Bool) (a : Sizes)
    (h : 0 < a 0) :
    Deg (turn sw (ThinMatmul.Border.plain F (a 0 - 1) (a (activeLeg sw))))
        (poly F a (outputLeg sw)) := by
  cases sw
  · change Deg (ThinMatmul.Border.plain F _ (a 1)) (convolution F (a 0) (a 1))
    refine Deg.select (Fin.cast (by omega)) id (Fin.cast (by omega)) ?_
    intro i j k
    simp [add_comm]
  · change Deg (ThinMatmul.Border.plain F _ (a 2)).mirror (convolution F (a 2) (a 0)).cycle
    refine Deg.select (Fin.cast (by omega)) (Fin.cast (by omega)) id ?_
    intro i j k
    rfl

def passive (F : Type u) [Field F] (H K : ℕ) (w : Sizes) :=
  (card F H K (w 1)).cycle.cycle.prod (card F H K (w 2)).cycle

theorem unpack_station (F : Type u) [Field F] (sw : Bool) (ha : 0 < a 0) (w : Sizes)
    (J H K : ℕ) :
    Deg (copies J (station F a w (outputLeg sw) H K))
      ((copies J (block F sw (a 0 - 1) (a (activeLeg sw)) (w 0) H K)).prod
       (passive F H K w)) := by
  apply (independently J ((plain_read F sw a ha).keep _)).trans
  apply (independently J (Deg.unassoc ..)).trans
  exact Deg.unassoc ..

theorem repack_station (F : Type u) [Field F] (sw : Bool) (ha : 0 < a 0) (w : Sizes)
    (J H K V : ℕ) :
    Deg ((copies J (block F sw (a 0 - 1) (a (activeLeg sw)) V H K)).prod
       (passive F H K w))
      (copies J (station F a (update w 0 V) (outputLeg sw) H K)) := by
  apply (Deg.assoc ..).trans
  apply independently
  apply (Deg.assoc ..).trans
  exact (plain_write F sw a ha).keep _

theorem passive_crop (F : Type u) [Field F] (K : ℕ) (w : Sizes) (hH : 10*P ≤ H) :
    Deg (passive F H K w) (passive F (H-4*P) (K+2*P) w) :=
  (crop_card F (by omega : H-4*P+2*P ≤ H) le_rfl).cycle.cycle.prod
    (crop_card F (by omega : H-4*P+2*P ≤ H) le_rfl).cycle

def Split (F : Type u) [Field F] (a v w : Sizes) (i o t : Fin 3) (p J H K P : ℕ) (μ : ℝ) :=
    ∃ ν ν' : ℝ, ∃ j j' V W : ℕ, ν+ν'=1 ∧
      Yield P J ((p+2)*(w i/(p+1))) μ ν j V ∧ Yield P J (w i/(p+1)) (1-μ) ν' j' W ∧
      Deg (copies J (station F a w o H K))
        ((copies j (station F v (update w i V) o (H-4*P) (K+2*P))).sum
         (copies j' (station F v (update w i W) t (H-4*P) (K+2*P))))

theorem fixed_split (F : Type u) [Field F] [Infinite F] (sw : Bool)
    {a v w : Sizes} {μ : ℝ}
    (ha : 0 < a 0) (hv : v 0 = a 0)
    (hstep : a (activeLeg sw) = v (activeLeg sw)+r)
    (size : (p+1)*r = v (activeLeg sw)+v (outputLeg sw)+(v 0-1))
    (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hW : P^3 ≤ w 0/(p+1)) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ)) (J : ℕ) :
    Split F a v w 0 (outputLeg sw) (activeLeg sw) p J H K P μ := by
  obtain ⟨ν,ν',j,j',V,W,tot,y,z,h⟩ := release F sw size hp hH hk hW hl hr J
  have hx := unpack_station F sw ha w J H K
  rw [hstep,← hv] at hx
  refine ⟨ν,ν',j,j',V,W,tot,y,z,hx.trans ?_⟩
  apply (h.prod (passive_crop F K w hH)).trans
  apply (Deg.distrib ..).trans
  have hL := repack_station F sw (show 0 < v 0 by omega) w j (H-4*P) (K+2*P) V
  have hR := repack_station F (!sw) (show 0 < v 0 by omega) w j' (H-4*P) (K+2*P) W
  rw [act_rev,read_rev] at hR
  exact hL.sum hR

end BorderRank.Steering
