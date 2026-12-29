import BorderRank.SteeringMartingaleSplit

/-!
# Gain on every wire, at all late halving entrances

A single reset to one endpoint in the first half followed by no
reset in the second half earns a definite gain from the opposite
endpoint. The discounted gain is therefore a supermartingale after
a small exponential tilt. This proves the uniform prefix estimate
without an appeal to Azuma's inequality.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real Finset
open scoped Classical
namespace Move

/-- Mass of the targeting opportunities on one leg. -/
def hits (i : Fin 3) : List Move → ℝ
  | [] => 0
  | a::as => (if a.target = i then a.θ else 0) + hits i as

theorem hits_nonneg (i : Fin 3) (as : List Move) : 0 ≤ hits i as := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact add_nonneg (by split <;> first | exact a.lo | exact le_rfl) ih

theorem reset_lower (as : List Move) (x : Position) (i : Fin 3) :
    exp (-duration as) * (hits i as + if x.out = i then 1 else 0) ≤
      (run as x).expect (fun y => if y.out = i then 1 else 0) := by
  induction as generalizing x with
  | nil => simp [duration,hits,run,Law.expect]
  | cons a as ih =>
    rw [run,Law.expect_bind,step,Law.expect,Law.expect,Law.expect]
    apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (ih (a.advance x false)) (sub_nonneg.mpr a.hi.le))
      (mul_le_mul_of_nonneg_left (ih (a.advance x true)) a.lo))
    simp only [advance,duration,neg_add,exp_add,no_reset,hits,Bool.false_eq_true,
      ite_false,ite_true]
    split
    · nlinarith only [mul_nonneg (sq_nonneg a.θ) (exp_pos (-duration as)).le,
        mul_nonneg (mul_nonneg a.lo (exp_pos (-duration as)).le) (hits_nonneg i as)]
    · nlinarith only [mul_nonneg (mul_nonneg a.lo (exp_pos (-duration as)).le) (hits_nonneg i as)]

def ordinary : List Move → Position → Position
  | [],x => x
  | a::as,x => ordinary as (a.advance x false)

theorem ordinary_mono (bs : List Move) (z : Position) (i : Fin 3) :
    z.gain i ≤ (ordinary bs z).gain i := by
  induction bs generalizing z with
  | nil => exact le_rfl
  | cons b bs ih => exact (b.gain_mono z false i).trans (ih _)

theorem ordinary_gain (as : List Move) (x : Position) (i : Fin 3)
    (hx : x.out = i+1) :
    x.gain i + 2*hits (i+2) as ≤ (ordinary as x).gain i := by
  induction as generalizing x with
  | nil => simp [ordinary,hits]
  | cons a as ih =>
    apply le_trans _ (ih (a.advance x false) hx)
    rw [hits]
    by_cases ha : a.target = i+2
    · have h : active i a.target x.out := Or.inr ⟨ha,hx⟩
      rw [ite_eq_left ha]
      simp only [advance,h,ite_true,Bool.false_eq_true,ite_false]
      linarith [a.time_ge]
    · rw [ite_eq_right ha,zero_add]
      exact add_le_add_left (a.gain_mono x false i) _

theorem ordinary_lower (as : List Move) (x : Position) (i : Fin 3)
    (f : Position → ℝ) (hf : ∀ y, x.gain i ≤ y.gain i → 0 ≤ f y) :
    exp (-duration as) * f (ordinary as x) ≤ (run as x).expect f := by
  induction as generalizing x with
  | nil => simp [duration,ordinary,run,Law.expect]
  | cons a as ih =>
    let l := a.advance x false
    let r := a.advance x true
    have hl := ih l (fun y hy => hf y ((a.gain_mono x false i).trans hy))
    have hr := ih r (fun y hy => hf y ((a.gain_mono x true i).trans hy))
    have he := hf _ ((a.gain_mono x true i).trans (ordinary_mono as r i))
    rw [duration,neg_add,exp_add,no_reset,ordinary,mul_assoc,run,Law.expect_bind,step,
      Law.expect,Law.expect,Law.expect]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr a.hi.le))
      (mul_nonneg a.lo ((mul_nonneg (exp_pos _).le he).trans hr))

theorem mono_gain (as : List Move) (x : Position) (i : Fin 3) (f g : Position → ℝ)
    (h : ∀ y, x.gain i ≤ y.gain i → f y ≤ g y) :
    (run as x).expect f ≤ (run as x).expect g := by
  induction as generalizing x with
  | nil => exact h x le_rfl
  | cons a as ih =>
    simp only [run,Law.expect_bind,step,Law.expect]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ (fun y hy => h y ((a.gain_mono x false i).trans hy)))
        (sub_nonneg.mpr a.hi.le))
      (mul_le_mul_of_nonneg_left (ih _ (fun y hy => h y ((a.gain_mono x true i).trans hy))) a.lo)

theorem discount (as bs : List Move) (x : Position) (i : Fin 3) :
    (run (as ++ bs) x).expect (fun y => exp (-y.gain i)) ≤
      (1 - exp (-duration (as ++ bs)) * hits (i+1) as *
        (1-exp (-2*hits (i+2) bs))) * exp (-x.gain i) := by
  let f := fun y : Position => exp (-x.gain i) - exp (-y.gain i)
  let D := (1-exp (-2*hits (i+2) bs))*exp (-x.gain i)
  have hn : 0 ≤ D := mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by linarith [hits_nonneg (i+2) bs]))) (exp_pos _).le
  have hf (y : Position) (hy : x.gain i ≤ y.gain i) : 0 ≤ f y :=
    sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hy))
  have hb (y : Position) (hy : x.gain i ≤ y.gain i) :
      (exp (-duration bs)*D) * (if y.out = i+1 then 1 else 0) ≤ (run bs y).expect f := by
    apply le_trans _ (ordinary_lower bs y i f (fun z hz => hf z (hy.trans hz)))
    by_cases h : y.out = i+1
    · rw [ite_eq_left h,mul_one]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have hh : exp (-(ordinary bs y).gain i) ≤ exp (-2*hits (i+2) bs)*exp (-x.gain i) := by
        rw [← exp_add, exp_le_exp]
        linarith [ordinary_gain bs y i h]
      unfold D f
      linarith
    · rw [ite_eq_right h,mul_zero]
      apply mul_nonneg (exp_pos _).le
      apply hf
      apply hy.trans
      exact ordinary_mono bs y i
  have hp := mono_gain as x i (fun y => (exp (-duration bs)*D) *
    (if y.out = i+1 then 1 else 0)) (fun y => (run bs y).expect f) hb
  rw [Law.expect_mul,← run_append] at hp
  unfold f at hp
  rw [Law.expect_sub,Law.expect_const] at hp
  have hl : exp (-duration as)*hits (i+1) as ≤
      (run as x).expect (fun y => if y.out = i+1 then 1 else 0) := by
    apply le_trans _ (reset_lower as x (i+1))
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    split <;> linarith
  have h := (mul_le_mul_of_nonneg_left hl (mul_nonneg (exp_pos (-duration bs)).le hn)).trans hp
  unfold D at h
  rw [duration_append,neg_add,exp_add]
  linarith

def rate (η : ℝ) : ℝ := η*(1-exp (-2*η))/4

theorem rate_pos {η : ℝ} (hη : 0 < η) : 0 < rate η := by
  have h : 0 < 1-exp (-2*η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold rate
  positivity

theorem halving_discount {as bs : List Move} {η : ℝ} (hη : 0 < η)
    (ht : duration (as ++ bs) = log 2)
    (ha : ∀ i, η ≤ hits i as) (hb : ∀ i, η ≤ hits i bs)
    (x : Position) (i : Fin 3) :
    (run (as ++ bs) x).expect (fun y => exp (-y.gain i)) ≤
      exp (-2*rate η) * exp (-x.gain i) := by
  apply (discount as bs x i).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply le_trans _ (Real.add_one_le_exp _)
  rw [ht,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
  have h : 0 ≤ 1-exp (-2*η) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h' : 1-exp (-2*η) ≤ 1-exp (-2*hits (i+2) bs) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith [hb (i+2)])) _
  unfold rate
  linarith only [mul_le_mul (ha (i+1)) h' h (hits_nonneg (i+1) as)]

end Move

def wireCharge (κ : ℝ) (d j : ℕ) (x : Position) : ℝ :=
  ∑ i : Fin 3, exp (2*κ*j-κ*d)*exp (-x.gain i)

def wireTest (κ : ℝ) (d j : ℕ) (x : Position) : Prop :=
  d ≤ j → ∀ i, κ*j ≤ x.gain i

theorem wire_bad {κ : ℝ} (hκ : 0 ≤ κ) {d j : ℕ} {x : Position}
    (h : ¬wireTest κ d j x) : 1 ≤ wireCharge κ d j x := by
  unfold wireTest at h
  push Not at h
  obtain ⟨hd,i,hi⟩ := h
  apply le_trans _ (single_le_sum (f := fun k : Fin 3 =>
    exp (2*κ*j-κ*d)*exp (-x.gain k)) (fun _ _ => by positivity) (mem_univ i))
  rw [← exp_add, one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hd) hκ]

theorem wire_drift {κ : ℝ} (d j : ℕ) (x : Position) (μ : Law Position)
    (h : ∀ i, μ.expect (fun y => exp (-y.gain i)) ≤ exp (-2*κ)*exp (-x.gain i)) :
    μ.expect (wireCharge κ d (j+1)) ≤ wireCharge κ d j x := by
  unfold wireCharge
  rw [Law.expect_sum]
  apply sum_le_sum
  intro i _
  rw [Law.expect_mul,Nat.cast_succ]
  apply le_trans (mul_le_mul_of_nonneg_left (h i) (exp_pos _).le)
  rw [← mul_assoc, ← exp_add]
  ring_nf
  exact le_rfl

/-- Probability of simultaneous linear growth on all wires, including
every halving from d onwards, for adaptive target lists. -/
theorem wire_survival {N d : ℕ} {η : ℝ} (hη : 0 < η)
    {a b : ℕ → Position → List Move}
    (ht : ∀ j < N, ∀ x, Move.duration (a j x ++ b j x) = log 2)
    (ha : ∀ j < N, ∀ x i, η ≤ Move.hits i (a j x))
    (hb : ∀ j < N, ∀ x i, η ≤ Move.hits i (b j x))
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    1 - 3*exp (-(Move.rate η)*d) ≤ Law.survive
      (fun j y => Move.run (a j y ++ b j y) y) (wireTest (Move.rate η) d) N 0 x := by
  have h := Law.maximal (N := N) (next := fun j y => Move.run (a j y ++ b j y) y)
    (test := wireTest (Move.rate η) d) (V := wireCharge (Move.rate η) d) (c := fun _ => 0)
    (fun _ _ => le_rfl)
    (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
    (fun _ _ _ => wire_bad (Move.rate_pos hη).le)
    (fun j hj y _ => by
      rw [add_zero]
      exact wire_drift d j y _ (Move.halving_discount hη (ht j hj y) (ha j hj y) (hb j hj y) y))
    (show 0+N ≤ N by omega) x
  simpa [wireCharge,hx,neg_mul] using h

end BorderRank.Steering
