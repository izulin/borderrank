import BorderRank.SteeringFixed

/-! A split with an arbitrary input chosen for the decrement. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {a v w : Sizes} {H K J r P p : ℕ} {μ : ℝ} {i o t : Fin 3}

theorem rotate_sum (A B : Tensor F) :
    Deg (A.cycle.sum B.cycle) (A.sum B).cycle := by
  refine Deg.select id id id ?_
  rintro (_|_) (_|_) (_|_) <;> rfl

theorem update_rotate (w : Sizes) (i : Fin 3) (W : ℕ) :
    rotate (update w i W) = update (rotate w) (back i) W := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem Split.unrotate (h : Split F (rotate a) (rotate v) (rotate w) (back i)
    (back o) (back t) p J H K P μ) :
    Split F a v w i o t p J H K P μ := by
  obtain ⟨ν,ν',j,j',V,W,eq,y,z,h⟩ := h
  have he : rotate w (back i) = w i := by fin_cases i <;> rfl
  rw [he] at y z
  rw [← update_rotate, ← update_rotate] at h
  have d := ((rotate_copies F a w o J H K).trans h).trans
    ((unrotate_copies F v (update w i V) o j _ _).sum
     (unrotate_copies F v (update w i W) t j' _ _))
  exact ⟨ν,ν',j,j',V,W,eq,y,z,(d.trans (rotate_sum ..)).cycle.cycle⟩

def size (a : Sizes) := a 0+a 1+a 2-1

theorem size_rotate (a : Sizes) : size (rotate a) = size a := by
  change a 1+a 2+a 0-1 = a 0+a 1+a 2-1
  omega

theorem split_zero (F : Type u) [Field F] [Infinite F]
    (ho : o ≠ 0) (ht : t ≠ 0) (hne : o ≠ t)
    (ha : 0 < a 0) (hv : ∀ j, a j = v j + if j=t then r else 0)
    (hsize : (p+2)*r = size a)
    (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hW : P^3 ≤ w 0/(p+1)) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ)) (J : ℕ) :
    Split F a v w 0 o t p J H K P μ := by
  have perms : ∃ sw, o = outputLeg sw ∧ t = activeLeg sw := by
    fin_cases o <;> fin_cases t <;> first | contradiction | decide
  obtain ⟨sw,rfl,rfl⟩ := perms
  have h0 : v 0 = a 0 := by simpa [Ne.symm ht] using (hv 0).symm
  have hx : a (activeLeg sw) = v (activeLeg sw)+r := by simpa using hv (activeLeg sw)
  have hy : a (outputLeg sw) = v (outputLeg sw) := by simpa [hne] using hv (outputLeg sw)
  have hs : a (activeLeg sw) + a (outputLeg sw) + a 0 =
      a 0+a 1+a 2 := by cases sw <;> simp [activeLeg,outputLeg] <;> omega
  apply fixed_split F sw ha h0 hx _ hp hH hk hW hl hr J
  unfold size at hsize
  rw [Nat.add_mul] at hsize ⊢
  omega

theorem split_others (F : Type u) [Field F] [Infinite F]
    (ho : o ≠ i) (ht : t ≠ i) (hne : o ≠ t)
    (ha : 0 < a i) (hv : ∀ j, a j = v j + if j=t then r else 0)
    (hsize : (p+2)*r = size a)
    (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hW : P^3 ≤ w i/(p+1)) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ)) (J : ℕ) :
    Split F a v w i o t p J H K P μ := by
  have hrot (a v : Sizes) (t : Fin 3) (h : ∀ j, a j = v j + if j=t then r else 0) :
      ∀ j, rotate a j = rotate v j + if j=back t then r else 0 := by
    intro j
    have he : j+1 = t ↔ j = back t := by fin_cases j <;> fin_cases t <;> decide
    simp only [rotate,h,he]
  have inj : Function.Injective back := fun _ _ e => add_right_cancel e
  fin_cases i
  · exact split_zero F ho ht hne ha hv hsize hp hH hk hW hl hr J
  · apply Split.unrotate
    exact split_zero F (inj.ne ho) (inj.ne ht) (inj.ne hne) ha (hrot a v t hv)
      (by rw [size_rotate]; exact hsize) hp hH hk hW hl hr J
  · apply Split.unrotate
    apply Split.unrotate
    exact split_zero F (inj.ne (inj.ne ho)) (inj.ne (inj.ne ht)) (inj.ne (inj.ne hne))
      ha (hrot _ _ _ (hrot a v t hv)) (by rw [size_rotate,size_rotate]; exact hsize)
      hp hH hk hW hl hr J

/-- A move targeting the current output only changes the assigned
length of that output. It earns no gain on any of the three wires. -/
theorem same_output (F : Type u) [Field F] (hH : 10*P ≤ H) (K J : ℕ)
    (w : Sizes) (o : Fin 3) (hv : ∀ j, a j = v j + if j=o then r else 0) :
    Deg (copies J (station F a w o H K)) (copies J (station F v w o (H-4*P) (K+2*P))) :=
  independently _ (crop_station F (by omega) (fun _ => le_rfl)
    (crop_poly F o (fun j _ => by rw [hv]; omega)))

end BorderRank.Steering
