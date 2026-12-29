import BorderRank.SteeringRound
import BorderRank.SteeringStates

/-! Relate the ideal exponential wire gains to the actual integer widths. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real
open scoped Classical
variable {D p J u w j : ℕ} {ν X Y : ℝ} {i : Fin 3} {x y : Position} {a : Move} {r : Bool}

def actual (X : ℝ) (x : Position) : Sizes := fun i => ⌊exp (X+x.gain i)⌋₊

def Follows (a : Move) (x : Position) (r : Bool) (y : Position) : Prop :=
  y.out = (a.advance x r).out ∧ ∀ i, y.gain i ≤ (a.advance x r).gain i

theorem active_iff (i j k : Fin 3) :
    Move.active i j k ↔ k ≠ i ∧ j ≠ i ∧ k ≠ j := by
  unfold Move.active
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem Follows.passive (h : Follows a x r y) (hY : Y ≤ X)
    (hneg : ¬Move.active i a.target x.out) : actual Y y i ≤ actual X x i := by
  have hg := h.2 i
  simp only [Move.advance,ite_eq_right hneg,add_zero] at hg
  exact Nat.floor_mono (exp_monotone (add_le_add hY hg))

def rawGain (p : ℕ) (r : Bool) := if r then 1 else p+2
def prob (a : Move) (r : Bool) := if r then a.θ else 1-a.θ

theorem prob_pos (h : a.θ = 1/((p:ℝ)+2)) (r : Bool) : 0 < prob a r := by
  cases r
  · exact sub_pos.mpr a.hi
  · change 0 < a.θ
    rw [h]; positivity

theorem prob_bound (h : a.θ = 1/((p:ℝ)+2)) (r : Bool)
    (hb : p+2 ≤ 4*D^6) : (1:ℝ) ≤ 4*(D:ℝ)^6*prob a r := by
  have hn : (p:ℝ)+2 ≤ 4*(D:ℝ)^6 := by exact_mod_cast hb
  have hs : (1:ℝ)/((p:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by simp)
  have hg : a.θ ≤ prob a r := by cases r <;> simp [prob]; linarith
  calc
    _ = ((p:ℝ)+2)*a.θ := by rw [h]; field_simp
    _ ≤ _ := mul_le_mul hn hg a.lo (by positivity)

theorem gain_eq (h : a.θ = 1/((p:ℝ)+2)) (r : Bool) :
    exp (if r then a.time else 2*a.time) =
      (rawGain p r:ℝ)/((p:ℝ)+1)/prob a r := by
  have ht : 1-a.θ = ((p:ℝ)+1)/((p:ℝ)+2) := by rw [h];field_simp;ring
  have he : exp a.time = ((p:ℝ)+2)/((p:ℝ)+1) := by
    rw [Move.time,exp_neg,exp_log (sub_pos.mpr a.hi),ht,inv_div]
  cases r
  · simp only [rawGain,prob,Bool.false_eq_true,ite_false,two_mul,exp_add,he,ht,
      Nat.cast_add,Nat.cast_ofNat]
    field_simp
  · simp only [rawGain,prob,ite_true,he,Nat.cast_one,h]
    field_simp

theorem Follows.active_gain (h : Follows a x r y) (hi : Move.active i a.target x.out)
    (hθ : a.θ = 1/((p:ℝ)+2)) (hY : Y ≤ X-debit D) :
    exp (Y+y.gain i) ≤ exp (-(debit D))*((rawGain p r:ℝ)*exp (X+x.gain i)/((p:ℝ)+1))/prob a r := by
  have h₁ := h.2 i
  simp only [Move.advance,ite_eq_left hi] at h₁
  apply (exp_monotone (add_le_add hY h₁)).trans
  rw [show X-debit D+(x.gain i+ (if r then a.time else 2*a.time)) =
      -(debit D)+(X+x.gain i)+(if r then a.time else 2*a.time) by ring,
      exp_add,exp_add,gain_eq hθ]
  exact le_of_eq (by ring)

theorem Follows.earned (h : Follows a x r y) (hi : Move.active i a.target x.out)
    (hθ : a.θ = 1/((p:ℝ)+2)) (hY : Y ≤ X-debit D)
    (hd : 10 ≤ D) (hb : p+2 ≤ 4*D^6) (hx : (D^30)^3 ≤ actual X x i/(p+1))
    (hy : Yield (D^30) J (rawGain p r*(actual X x i/(p+1))) (prob a r) ν j w) :
    (∀ k, actual Y y k ≤ update (actual X x) i w k) ∧
    J*(exp (-(debit D))*prob a r) - (D:ℝ)^60 ≤ j := by
  have hp := prob_bound hθ r hb
  refine ⟨?_,(hy.rate hd hp).2⟩
  intro k
  by_cases hk : k=i
  · subst k
    rw [update,ite_eq_left rfl]
    exact hy.growth hd hp hx le_rfl (h.active_gain hi hθ hY)
  · rw [update,ite_eq_right hk]
    have hneg : ¬Move.active k a.target x.out := by
      intro h'
      have same : ∀ i k j o, Move.active i j o → Move.active k j o → k=i := by unfold Move.active; decide
      exact hk (same _ _ _ _ hi h')
    exact h.passive (hY.trans (sub_le_self _ (debit_bounds hd).1)) hneg

end BorderRank.Steering
