import BorderRank.SteeringMartingaleActual
import BorderRank.SteeringMartingaleJoint

/-! # Rounding cumulative gains down at every move -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real

def Close (e : ℝ) (x y : Position) : Prop := x.out = y.out ∧ ‖x.gain-y.gain‖ ≤ e

namespace Move

def floorPos (δ : ℝ) (x : Position) : Position :=
  ⟨x.out,fun i => δ*⌊x.gain i/δ⌋⟩

theorem floorPos_bounds {δ : ℝ} (hδ : 0 < δ) (x : Position) (i : Fin 3) :
    (floorPos δ x).gain i ≤ x.gain i ∧ x.gain i < (floorPos δ x).gain i + δ := by
  have hl := (le_div_iff₀ hδ).mp (Int.floor_le (x.gain i/δ))
  have hu := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x.gain i/δ))
  unfold floorPos
  dsimp only
  constructor <;> linarith

theorem floorPos_close {δ : ℝ} (hδ : 0 < δ) (x : Position) :
    Close δ (floorPos δ x) x := by
  refine ⟨rfl,(pi_norm_le_iff_of_nonneg hδ.le).mpr (fun i => ?_)⟩
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [floorPos_bounds hδ x i]

theorem advance_close {e : ℝ} {x y : Position} (h : Close e x y) (a : Move) (r : Bool) :
    Close e (a.advance x r) (a.advance y r) := by
  refine ⟨by simp [advance,h.1],?_⟩
  have he : (a.advance x r).gain - (a.advance y r).gain = x.gain-y.gain := by
    funext i
    simp only [Pi.sub_apply,advance]
    rw [h.1,add_sub_add_right_eq_sub]
  rw [he]
  exact h.2

theorem advance_le (a : Move) (x : Position) (r : Bool) :
    ‖(a.advance x r).gain-x.gain‖ ≤ 2*a.time := by
  have ht := a.time_nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*a.time)).mpr
  intro i
  simp only [Pi.sub_apply,Real.norm_eq_abs,advance,add_sub_cancel_left]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def rounded (δ : ℝ) : List Move → Position → Law Position
  | [],x => .pure x
  | a::as,x => (a.step x).bind (fun y => rounded δ as (floorPos δ y))

theorem rounded_step (δ : ℝ) (a : Move) (as : List Move) (x : Position)
    (f : Position → ℝ) :
    (rounded δ (a::as) x).expect f =
      (1-a.θ)*(rounded δ as (floorPos δ (a.advance x false))).expect f +
      a.θ*(rounded δ as (floorPos δ (a.advance x true))).expect f := by
  rw [rounded,Law.expect_bind]
  rfl

theorem compare {δ e : ℝ} (hδ : 0 < δ) {x y : Position} (hx : Close e x y)
    (as : List Move) {f g : Position → ℝ}
    (hg : ∀ u v, Close (e+as.length*δ) u v →
      ‖v.gain-y.gain‖ ≤ 2*duration as → f u ≤ g v) :
    (rounded δ as x).expect f ≤ (run as y).expect g := by
  induction as generalizing e x y with
  | nil => exact hg x y (by simpa using hx) (by simp [duration])
  | cons a as ih =>
    have h (r : Bool) :
        (rounded δ as (floorPos δ (a.advance x r))).expect f ≤
        (run as (a.advance y r)).expect g := by
      have h₁ := advance_close hx a r
      have h₂ : Close (e+δ) (floorPos δ (a.advance x r)) (a.advance y r) := by
        refine ⟨h₁.1,?_⟩
        exact (norm_sub_le_norm_sub_add_norm_sub _ (a.advance x r).gain _).trans
          ((add_le_add (floorPos_close hδ (a.advance x r)).2 h₁.2).trans (add_comm _ _).le)
      apply ih h₂
      intro u v hc hv
      apply hg
      · rw [List.length_cons,Nat.cast_succ,show e+(as.length+1:ℝ)*δ=e+δ+as.length*δ by ring]
        exact hc
      · apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (a.advance y r).gain _)
        rw [duration]
        linarith only [hv,advance_le a y r]
    rw [rounded_step,run,Law.expect_bind,step,Law.expect,Law.expect,Law.expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr a.hi.le))
      (mul_le_mul_of_nonneg_left (h true) a.lo)

theorem rounded_discount {as bs : List Move} {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (ht : duration (as ++ bs) = log 2)
    (ha : ∀ i, η ≤ hits i as) (hb : ∀ i, η ≤ hits i bs)
    (he : (as++bs).length * δ ≤ rate η) (x : Position) (i : Fin 3) :
    (rounded δ (as++bs) x).expect (fun y => exp (-y.gain i)) ≤
      exp (-2*(rate η/2)) * exp (-x.gain i) := by
  apply le_trans (compare hδ (x := x) (y := x) (e := 0) ⟨rfl,by simp⟩ _
    (g := fun y => exp (rate η)*exp (-y.gain i)) (fun u v huv _ => by
      rw [← exp_add,exp_le_exp]
      have h := (coord_le _ i).trans huv.2
      rw [Pi.sub_apply,abs_le] at h
      linarith))
  rw [Law.expect_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (halving_discount hη ht ha hb x i) (exp_pos _).le)
  rw [← mul_assoc,← exp_add,show rate η + -2*rate η = -2*(rate η/2) by ring]

end Move

namespace GoodPath

def roundedKernel (δ : ℕ → ℝ) : Kernel := fun j => Move.rounded (δ j)

def roundCost (δ : ℕ → ℝ) : ℕ → Lists → ℝ
  | _,[] => 0
  | j,a::as => a.length*δ j + roundCost δ (j+1) as

theorem evolve_compare {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) (j : ℕ) (as : Lists)
    {e : ℝ} {x y : Position} (hx : Close e x y) {f g : Position → ℝ}
    (hg : ∀ u v, Close (e+roundCost δ j as) u v →
      ‖v.gain-y.gain‖ ≤ 2*Move.duration as.flatten → f u ≤ g v) :
    (evolve (roundedKernel δ) j as x).expect f ≤ (Move.run as.flatten y).expect g := by
  induction as generalizing j e x y with
  | nil => exact hg x y (by simpa [roundCost] using hx) (by simp [Move.duration])
  | cons a as ih =>
    rw [evolve,Law.expect_bind,List.flatten_cons,Move.run_append]
    apply Move.compare (hδ _) hx
    intro u v huv hv
    apply ih _ huv
    intro u' v' huv' hv'
    apply hg
    · rw [roundCost,← add_assoc]
      exact huv'
    · apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ v.gain _)
      rw [List.flatten_cons,Move.duration_append]
      linarith only [hv,hv']

end GoodPath
end BorderRank.Steering
