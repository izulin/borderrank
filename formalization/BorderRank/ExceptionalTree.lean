import BorderRank.TripodCappedTree
import BorderRank.TripodPlay

/-! # Variable stopping times with multiple answers per leaf

An auxiliary wire clears all split denominators. Its size is unrestricted
and cancels out of the final spectral inequality. At a successful leaf
we use the remaining polynomial to pay for independent copies of the
unfilled sides. Reserving space for all of them avoids selecting a
single bin of final prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Real Steering
universe u
variable {K : Type u} [Field K] {h : Arms}

def legs (x : Triple) (i : Leg) : ℝ :=
  if i=0 then x 1+x 2 else if i=1 then x 2+x 0 else x 1+x 0

def rate (h : Arms) (x : Triple) := Walk.price h (legs x)

theorem rate_sub (h : Arms) (x y : Triple) : rate h (x-y) = rate h x - rate h y := by
  norm_num [rate,Walk.price,legs]; ring

theorem cost_lower {w : Size} {x : Triple} (h : Arms) (hw : ∀ i, exp (x i) ≤ w i) :
    exp (rate h x) ≤ Walk.cost h (dim w) := by
  have d (i : Leg) : exp (legs x i) ≤ dim w i := by
    rcases leg_cases i with rfl|rfl|rfl <;> norm_num [legs,dim,exp_add] <;>
      exact mul_le_mul (hw _) (hw _) (exp_pos _).le (Nat.cast_nonneg _)
  unfold rate Walk.price Walk.cost
  rw [exp_add,exp_add,mul_comm h.X,mul_comm h.Y,mul_comm h.Z,
    exp_mul,exp_mul,exp_mul]
  exact mul_le_mul (mul_le_mul (rpow_le_rpow (exp_pos _).le (d 0) h.Xpos.le)
    (rpow_le_rpow (exp_pos _).le (d 1) h.Ypos.le) (by positivity) (by positivity))
    (rpow_le_rpow (exp_pos _).le (d 2) h.Zpos.le) (by positivity) (by positivity)

/-- A box alongside the auxiliary wire. The gain of the physical wire
and the multiplicative shrinkage of the box cancel exactly. -/
def Fits (c : Triple) (x : Position) (w b : Size) : Prop :=
  ∀ i, (b i:ℝ) * exp (legs x.gain i) = dim w i * (roundCap c i:ℝ)

theorem Fits.cost_eq {c : Triple} {b w : Size} {x : Position} (f : Fits c x w b) (h : Arms) :
    Walk.cost h b * exp (rate h x.gain) = Walk.cost h (dim w) * Walk.cost h (roundCap c) := by
  have eq (i : Leg) (a : ℝ) : (b i:ℝ)^a * exp (a*legs x.gain i) =
      (dim w i:ℝ)^a * (roundCap c i:ℝ)^a := by
    rw [mul_comm a,exp_mul,← mul_rpow (Nat.cast_nonneg _) (exp_pos _).le,
      f i,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  unfold Walk.cost rate Walk.price
  rw [exp_add,exp_add]
  calc
    _ = ((b 0:ℝ)^h.X * exp (h.X*legs x.gain 0)) *
      ((b 1:ℝ)^h.Y * exp (h.Y*legs x.gain 1)) *
      ((b 2:ℝ)^h.Z * exp (h.Z*legs x.gain 2)) := by ring
    _ = _ := by rw [eq,eq,eq]; ring

theorem fits_eq {c : Triple} {x : Position} {b w : Size} :
    Fits c x w b ↔ Walk.Fits c (asState x) (dim w) b := by
  have he : legs x.gain = logDim x := by
    funext i
    rcases leg_cases i with rfl|rfl|rfl <;> norm_num [legs,logDim,Fin.add_def]
    ring
  unfold Fits Walk.Fits asState
  rw [he]

def Yield (s : Contact K h) (c q : Triple) (a : Size) (x : Position) (v : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ w b : Size, Positive w → Positive b →
    clears n w → clears n b → Fits c x w b →
    v * exp (rate h q) ≤ normalizedPhi s ((node K a w x.out).prod (unitTensor K 1)) b *
        Walk.cost h (roundCap c)

variable {s : Contact K h} {c : Triple} {a w b : Size} {x : Position} {q : Triple} {u v : ℝ}

theorem miss (s : Contact K h) (c q : Triple) (a : Size) (x : Position) :
    Yield s c q a x 0 := by
  refine ⟨1,one_pos,fun w b _ _ _ _ _ => ?_⟩
  rw [zero_mul]
  exact mul_nonneg (normalized_nonneg ..) (by unfold Walk.cost; positivity)

theorem Yield.weaken (y : Yield s c q a x v) (hu : u ≤ v) : Yield s c q a x u := by
  obtain ⟨n,pn,bound⟩ := y
  exact ⟨n,pn,fun w b pw pb rw rb f => (mul_le_mul_of_nonneg_right hu
    (exp_pos _).le).trans (bound w b pw pb rw rb f)⟩

theorem Yield.crop {a' : Size} (y : Yield s c q a x v)
    (le : ∀ k, k ≠ x.out → a k ≤ a' k) : Yield s c q a' x v := by
  obtain ⟨n,pn,bound⟩ := y
  refine ⟨n,pn,fun w b pw pb rw rb f => (bound w b pw pb rw rb f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (phi_mono s (((poly_crop K le).right _).right _) b)
    (by unfold Walk.cost; positivity)

/-- At a retained state, use the scalar supply for m independent copies. -/
theorem terminal [Infinite K] (s : Contact K h) {m : ℕ} {r : Size}
    (supply' : ∀ k, k ≠ x.out → m * br (wire K r) ≤ a k)
    (target : ∀ i, exp ((q-x.gain) i) ≤ r i)
    (space : ∀ i, (m:ℝ)*dim r i*exp (legs x.gain i) ≤ roundCap c i) :
    Yield s c q a x m := by
  refine ⟨1,one_pos,fun w b pw pb _ _ f => ?_⟩
  let D := batch m (wire K r)
  let E := D.prod (wire K w)
  have inj : (node K a w x.out).prod (unitTensor K 1) ⊵ E := by
    have sv : poly K a x.out ⊵ D := (supply K supply').trans
      (br_le_iff.mp (br_batch (wire K r) m))
    exact (Deg.swap _ _).trans ((Deg.one _).trans (sv.right _))
  have le (i : Leg) : Capped.size E i ≤ b i := by
    dsimp only [E,D,batch]
    rw [product_size,product_size,wire_size,wire_size]
    have dimu : Capped.size (unitTensor K m) i = m := by
      rcases leg_cases i with rfl|rfl|rfl <;> exact Fintype.card_fin _
    rw [dimu]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul]
    apply le_of_mul_le_mul_right _ (exp_pos (legs x.gain i))
    rw [f i]
    linarith only [mul_le_mul_of_nonneg_left (space i) (Nat.cast_nonneg (α:=ℝ) (dim w i))]
  have pay := s.le_phi inj (le 0) (le 1) (le 2)
  have pr : Positive r := fun i => by exact_mod_cast (exp_pos _).trans_le (target i)
  dsimp only [E,D] at pay
  rw [s.mul,s.copies,← wire_price s pr,← wire_price s pw] at pay
  have est := cost_lower h target
  rw [rate_sub,exp_sub,div_le_iff₀ (exp_pos _)] at est
  rw [normalizedPhi,div_mul_eq_mul_div,le_div_iff₀ (cost_pos h pb)]
  have t := mul_le_mul_of_nonneg_left est
    (show 0 ≤ (m:ℝ) * Walk.cost h b from mul_nonneg (Nat.cast_nonneg _) (cost_pos h pb).le)
  linarith only [t,mul_le_mul_of_nonneg_right pay (show 0 ≤ Walk.cost h (roundCap c) by unfold Walk.cost; positivity),
    congrArg (fun y => (m:ℝ)*Walk.cost h (dim r)*y) (f.cost_eq h)]

end BorderRank.Exceptional.Stop
