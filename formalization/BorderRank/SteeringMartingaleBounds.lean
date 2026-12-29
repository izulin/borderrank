import BorderRank.SteeringMartingaleCoordinates

/-! # Pathwise error bounds in the three original coordinates -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real Finset

theorem coord_le (v : Triple) (i : Fin 3) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i

theorem dot_le (x y : Triple) : |dot x y| ≤ 3*‖x‖*‖y‖ := by
  have ha (i : Fin 3) : |x i*y i| ≤ ‖x‖*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (coord_le x i) (coord_le y i) (abs_nonneg _) (norm_nonneg _)
  unfold dot
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha 0),abs_le.mp (ha 1),abs_le.mp (ha 2)]

theorem gain_le (x y : Triple) : ‖gain x y‖ ≤ 4*‖x‖*‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have ha (j k : Fin 3) : |x j*y k| ≤ ‖x‖*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (coord_le x j) (coord_le y k) (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,gain,abs_le]
  constructor <;> linarith only [abs_le.mp (ha (i+1) (i+2)),abs_le.mp (ha (i+2) (i+1))]

def normProj (z : Triple) :=
  ‖z‖*(3*‖fun i => (side z i)⁻¹‖ + 3*‖prices z‖)

theorem normProj_nonneg (z : Triple) : 0 ≤ normProj z := by
  unfold normProj
  positivity

theorem proj_le (z v : Triple) : ‖proj z v‖ ≤ normProj z*‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (normProj_nonneg z) (norm_nonneg v))).mpr
    fun i => ?_
  let w := fun j => (side z j)⁻¹
  have h (j : Fin 3) : |v j/side z j| ≤ ‖v‖*‖w‖ := by
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul (coord_le v j) (coord_le w j) (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,proj,abs_mul,normProj,mul_assoc]
  apply mul_le_mul (coord_le z i) _ (abs_nonneg _) (norm_nonneg _)
  rw [abs_le]
  change _ ≤ _ ∧ _ ≤ (3*‖w‖ + 3*‖prices z‖)*‖v‖
  constructor <;> linarith only [abs_le.mp (h i),abs_le.mp (h (i+1)),abs_le.mp (h (i+2)),
    abs_le.mp (dot_le (prices z) v)]

namespace Law
variable {α β : Type*}

def All (μ : Law α) (P : α → Prop) : Prop :=
  match μ with
  | .pure x => P x
  | .split _ _ _ l r => All l P ∧ All r P

theorem All.bind {μ : Law α} {P : α → Prop} {Q : β → Prop} {f : α → Law β}
    (h : μ.All P) (hf : ∀ x, P x → (f x).All Q) : (μ.bind f).All Q := by
  induction μ with
  | pure x => exact hf x h
  | split _ _ _ _ _ hl hr => exact ⟨hl h.1,hr h.2⟩

theorem mono_on {μ : Law α} {P : α → Prop} {f g : α → ℝ} (h : μ.All P)
    (hfg : ∀ x, P x → f x ≤ g x) : μ.expect f ≤ μ.expect g := by
  induction μ with
  | pure x => exact hfg x h
  | split p lo hi l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl h.1) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (hr h.2) lo)

end Law

namespace Move

theorem unit_le (i : Fin 3) : ‖unit i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  unfold unit
  split <;> simp

theorem track_total (a : Move) (x : Tracked) (r : Bool) :
    total (a.track x r).M = total x.M := by
  let c : ℝ := (if r then 1 else 0)-a.θ
  change total (x.M + c • (unit a.target - unit x.pos.out)) = _
  rw [total_add,total_smul,total_sub,total_unit,total_unit,sub_self,mul_zero,add_zero]

theorem walk_centered (as : List Move) (x : Tracked) (h : total x.M = 0) :
    (walk as x).All (fun u => total u.M = 0) := by
  induction as generalizing x with
  | nil => exact h
  | cons a as ih =>
    rw [walk]
    exact Law.All.bind (P := fun u : Tracked => total u.M = 0)
      ⟨(a.track_total x false).trans h,(a.track_total x true).trans h⟩ ih

def deviation (z : Triple) (s t : ℝ) (x : Position) (u : Tracked) :=
  Phase.noise s t (start z x) (start z u.pos) - u.M

variable {z : Triple} {s t d : ℝ} {x : Position} {u : Tracked}

theorem deviation_le (hp : ∀ i, 0 < z i) (ht : total z = 1)
    (hs : 0 < s) (hst : t ≤ s) (hm : total u.M = 0)
    (hd : ‖bias z s x‖ ≤ d) :
    ‖deviation z s t x u‖ ≤ normProj z *
      (4*d*((s-t)*d+ (‖u.M‖+2)) + ‖discrepancy z s t x u‖) := by
  have hd' := (norm_nonneg _).trans hd
  have hs' := sub_nonneg.mpr hst
  have h₁ : ‖centered x u‖ ≤ ‖u.M‖ + 2 := by
    apply le_trans (norm_sub_le _ _)
    apply add_le_add le_rfl
    apply le_trans (norm_sub_le _ _)
    linarith only [unit_le u.pos.out,unit_le x.out]
  have h₂ : ‖(s-t) • bias z s x + centered x u‖ ≤ (s-t)*d+(‖u.M‖+2) := by
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_of_nonneg hs']
    exact add_le_add (mul_le_mul_of_nonneg_left hd hs') h₁
  rw [deviation,noise_identity hp ht hs t x u hm,mul_add]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ (proj_le _ _)
  apply le_trans (proj_le _ _)
  apply mul_le_mul_of_nonneg_left _ (normProj_nonneg _)
  exact (gain_le _ _).trans (mul_le_mul (by linarith) h₂ (norm_nonneg _) (by positivity))

theorem residual_le (hp : ∀ i, 0 < z i) (ht : total z = 1) (hm : total u.M = 0)
    (hd : ‖bias z s x‖ ≤ d) :
    |Phase.residual (prices z) s t (start z x) (start z u.pos)| ≤ 3*‖prices z‖ *
      (‖discrepancy z s t x u‖ + 4*d*(‖deviation z s t x u‖+2)) := by
  have hd' := (norm_nonneg _).trans hd
  let e := Phase.noise s t (start z x) (start z u.pos)
  have h₁ : ‖centered x u - e‖ ≤ ‖deviation z s t x u‖+2 := by
    rw [centered,sub_right_comm]
    apply le_trans (norm_sub_le _ _)
    rw [norm_sub_rev u.M e]
    apply add_le_add le_rfl
    apply le_trans (norm_sub_le _ _)
    linarith only [unit_le u.pos.out,unit_le x.out]
  rw [price_identity hp ht s t x u hm,mul_add]
  apply le_trans (abs_add_le _ _)
  apply add_le_add (dot_le _ _) _
  apply le_trans (dot_le _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (gain_le _ _).trans (mul_le_mul (by linarith) h₁ (norm_nonneg _) (by positivity))

end Move
end BorderRank.Steering
