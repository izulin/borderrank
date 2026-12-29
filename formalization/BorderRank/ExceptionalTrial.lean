import BorderRank.ExceptionalList

/-! # Finite stopping trials

The stopping rule uses only integer lengths and the actual transition law.
To pay for all required outputs we can rescale every length by the same
integer factor, with one distinguished endpoint counted only once. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Real Steering
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms} {k P N d : ℕ}
    {x : Triple → Prop} {a b : Size} {q : Triple} {y : Position} {v c U B C L A : ℝ}

def expand (d : ℕ) (a : Size) : Size :=
  fun i => if i=0 then d*(a i-1)+1 else d*a i

theorem expand_pos (hd : 0 < d) (ha : Positive a) : Positive (expand d a) := by
  intro i
  unfold expand
  split
  · omega
  exact Nat.mul_pos hd (ha _)

theorem expand_big (ha : 2 ≤ a 0) (i : Leg) :
    (d:ℝ)*a i ≤ 2*(expand d a i:ℝ) := by
  by_cases hi : i=0
  · subst i
    simp only [expand,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ a 0),Nat.cast_one]
    have h₀ : (2:ℝ) ≤ a 0 := by exact_mod_cast ha
    linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) d)]
  rw [expand,ite_eq_right hi,Nat.cast_mul]
  linarith [show (0:ℝ) ≤ d*(a i:ℝ) by positivity]

theorem expand_length (pa : Positive a) (d : ℕ) :
    expand d a 0 + expand d a 1 + expand d a 2 = d*(a 0 + a 1 + a 2 - 1)+1 := by
  have h₀ := pa 0
  norm_num [expand]
  rw [show a 0+a 1+a 2-1 = a 0-1+a 1+a 2 by omega]
  ring

theorem expand_change {j : Leg} {r : ℕ} (pa : Positive a) :
    expand d (change a j (a j+r)) =
      change (expand d a) j (expand d a j+d*r) := by
  funext i
  by_cases hj : i=j
  · subst i
    by_cases hj' : j=0
    · subst j
      have h₀ := pa 0
      simp only [expand,change,ite_true,show a 0+r-1=a 0-1+r by omega]
      ring
    simp [expand,hj',change,mul_add]
  simp [expand,change,hj]

inductive Trial (h : Arms) (k P N : ℕ) (c U B : ℝ) (x : Triple → Prop) (q : Triple) :
    Size → Position → ℝ → Prop where
  | miss (a : Size) (y : Position) : Trial h k P N c U B x q a y 0
  | hit {a : Size} {y : Position} {u t : ℝ} {w : Triple} :
      x w → 32*U ≤ t → t ≤ poly k ^ P →
      Close h (q-y.gain-w) c t B → |excess h u y| ≤ poly k^2/8 →
      2 ≤ a 0 → (∀ i, i ≠ y.out → (N:ℝ)*exp (-u) ≤ poly k * a i) →
      Trial h k P N c U B x q a y (exp (excess h u y))
  | weaken {a : Size} {y : Position} {v v' : ℝ} : v ≤ v' → Trial h k P N c U B x q a y v' →
      Trial h k P N c U B x q a y v
  | split {a : Size} {y : Position} {j : Leg} {p r : ℕ} {v u : ℝ} :
      (∀ i, 0 < a i) → (p+1)*r+1 = a 0+a 1+a 2 →
      Trial h k P N c U B x q a ((Targets.act p j).advance y false) v →
      Trial h k P N c U B x q a ((Targets.act p j).advance y true) u →
      Trial h k P N c U B x q (change a j (a j+r)) y ((1-switch p)*v+switch p*u)

theorem stages {as : List Move} (hs : Capped.Ready a b as) (f : Position → ℝ)
    (ok : (Move.run as y).All (fun z => Trial h k P N c U B x q b z (f z))) :
    Trial h k P N c U B x q a y ((Move.run as y).expect f) := by
  induction hs generalizing y with
  | nil => exact ok
  | cons pos len _ ih => exact .split pos len (ih ok.1) (ih ok.2)

theorem Trial.pay {s : Contact K h} (li : ∀ i, s.Li i)
    (t : Trial h k P N c U B x q a y v)
    (hc : Upper.{u} c C U) (cheap : ∀ w, x w → Pos w ∧ (br (product K w):ℝ) ≤ L*exp (rate h w))
    (hl : 0 < L) (hd : 0 < d) (hA : 0 < A)
    (low : 1 ≤ A * exp (-(poly k^2/8)))
    (high : 8*(A * exp (poly k^2/8)) ≤ exp (poly k^2))
    (pay : 4 * poly k * A * L * fee C B (poly k ^ P) * exp (rate h q) ≤ (d:ℝ)*N) :
    Yield s (cap (poly k^2) q) q (expand d a) y (A*v) := by
  induction t with
  | miss => rw [mul_zero]; exact Stop.miss ..
  | weaken h _ ih => exact ih.weaken (mul_le_mul_of_nonneg_left h hA.le)
  | @hit a y u t w hit hi hm close price n av =>
    have lo := low.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp price).1) hA.le)
    have up := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp price).2) hA.le)
      (by norm_num : (0:ℝ) ≤ 8)).trans high
    apply complete hc hi close hl.le (cheap _ hit).1 (cheap _ hit).2 lo up
    intro i ne
    have h' : fee C B t ≤ fee C B (poly k ^ P) := by
      unfold fee
      have hp := hc.1
      gcongr
    have pp := poly_pos k
    have px := exp_pos (-u)
    have h₀ := mul_le_mul_of_nonneg_right pay px.le
    have h₁ := mul_le_mul_of_nonneg_left (av i ne) (Nat.cast_nonneg (α:=ℝ) d)
    have h₂ := mul_le_mul_of_nonneg_left (expand_big (d:=d) n i) pp.le
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'
      (show 0 ≤ 2*A*L by positivity)) (exp_pos _).le)
    apply le_of_mul_le_mul_left _ pp
    rw [sub_eq_add_neg,exp_add]
    linarith only [h₀,h₁,h₂]
  | @split a y j p r v u ha len _ _ ih₁ ih₂ =>
    rw [expand_change ha,mul_add,mul_left_comm A (1-switch p),mul_left_comm A (switch p)]
    apply Stop.split li (expand_pos hd ha) _ ih₁ ih₂
    rw [expand_length ha,← len,Nat.add_sub_cancel]
    ring

end BorderRank.Exceptional.Stop
