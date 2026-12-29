import BorderRank.SteeringMartingaleCompensator

/-! # From balanced integer target lists to phase discrepancies -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real

namespace Move
theorem walk_append (as bs : List Move) (x : Tracked) (f : Tracked → ℝ) :
    (walk (as ++ bs) x).expect f = (walk as x).expect (fun y => (walk bs y).expect f) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,walk,Law.expect_bind,ih]

def Reliable (v : Triple) (as : List Move) (C : ℝ) : Prop :=
  ∀ t x, (walk as x).Budget
    (fun y => ‖offset v (t+duration as) y - offset v t x‖) C

theorem Reliable.append {v : Triple} {as bs : List Move} {C D : ℝ}
    (ha : Reliable v as C) (hb : Reliable v bs D) :
    Reliable v (as ++ bs) (C+D) := by
  intro t x
  have h := (ha t x).bind (k := walk bs)
    (g := fun y z => ‖offset v (t+duration as+duration bs) z - offset v (t+duration as) y‖)
    (u := fun z => ‖offset v (t+duration as+duration bs) z - offset v t x‖)
    (hb (t+duration as)) (fun y z => by
      exact le_trans (norm_sub_le_norm_sub_add_norm_sub _ (offset v (t+duration as) y) _) (add_comm _ _).le)
  unfold Law.Budget at *
  simp only [walk_append,Law.expect_bind,duration_append,← add_assoc] at h ⊢
  exact h

theorem Reliable.at_start {v z : Triple} {as : List Move} {s t C : ℝ} {x : Position}
    (h : Reliable v as C) (hv : v = z + bias z s x) (ht : duration as = s-t) :
    (proxy as x).Budget (fun u => ‖discrepancy z s t x u‖) C := by
  specialize h 0 ⟨x,0⟩
  have he (u : Tracked) :
      offset v (0+duration as) u - offset v 0 ⟨x,0⟩ = discrepancy z s t x u := by
    rw [ht,hv]
    funext i
    simp only [offset,discrepancy,leading,gain,centered,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  simp only [he] at h
  exact h
end Move

namespace Targets
open Move

def delta (w : Triple) (l : Plan) : Triple := fun i => (l.count i:ℝ) - l.length*w i

theorem delta_cons (w : Triple) (i : Fin 3) (l : Plan) :
    delta w (i::l) = unit i - w + delta w l := by
  funext j
  by_cases h : i=j
  · subst i
    simp [delta,unit]
    ring
  · simp [delta,unit,h]
    ring

theorem delta_bound {w : Triple} {l : Plan} (h : Discrepancy l w 14)
    (k : ℕ) (hk : k ≤ l.length) : ‖delta w (l.take k)‖ ≤ 14 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 14)).mpr
  intro i
  simpa only [Real.norm_eq_abs,delta,List.length_take,min_eq_left hk] using h k hk i

def meshSize (m : ℕ) := 1/((m:ℝ)+1)

theorem mesh_pos (m : ℕ) : 0 < meshSize m := by unfold meshSize; positivity

theorem mesh_anti {m n : ℕ} (hmn : m ≤ n) : meshSize n ≤ meshSize m := by
  unfold meshSize
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

theorem mesh_diff (m : ℕ) (i : Fin 3) :
    |(act m i).θ - meshSize m| ≤ meshSize m ^ 2 := by
  change |1/((m:ℝ)+2) - 1/((m:ℝ)+1)| ≤ (1/((m:ℝ)+1))^2
  have h : 1/((m:ℝ)+2) ≤ 1/((m:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  field_simp
  linarith

theorem trial_budget {v w Y : Triple} {m n : ℕ} {i : Fin 3} (hmn : m ≤ n)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hY : ‖Y+(unit i-w)‖ ≤ 14) (t : ℝ) (x : Tracked) :
    let a := act n i
    (a.trial x).Budget
      (fun y => ‖adjusted v (Y+(unit i-w)) (t+a.time) (meshSize n) y -
        adjusted v Y t a.θ x‖) (meshSize m ^ 2 + meshSize m * ‖w-v‖) := by
  let β := meshSize m
  have hβ : 0 < β := mesh_pos _
  have hβ' : β ≤ 1 := by
    unfold β meshSize
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hθ := mesh_anti hmn
  have hτ : (act n i).time ≤ β := (time_le n i).trans hθ
  have hd : |(act n i).θ - meshSize n| ≤ β^2 :=
    (mesh_diff n i).trans (pow_le_pow_left₀ (mesh_pos _).le hθ 2)
  have h (r : Bool) := adjusted_bound (t := t) (mesh_pos n).le hθ hτ hd hv hY x r
  let u := 120*β^2 + 8*β*‖w-v‖
  let u' := u+58*β
  have h₁ : 0 ≤ u := by unfold u; positivity
  have h₂ : u ≤ u' := by unfold u';linarith
  have h₃ : u' ≤ 256 := by
    have ha : ‖w-v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    unfold u' u
    nlinarith only [mul_le_mul hβ' ha (norm_nonneg _) zero_le_one,hβ',
      pow_le_pow_left₀ hβ.le hβ' 2]
  dsimp only
  apply Law.Budget.small (u := u) (v := u') (act n i).lo (act n i).hi.le
    (by simpa only [bit,Bool.false_eq_true,ite_false,ite_true,mul_one,mul_zero,add_zero] using! h false) (by simpa only [bit,Bool.false_eq_true,ite_false,ite_true,mul_one,mul_zero,add_zero] using! h true) h₁ h₂ h₃
  change (1-(act n i).θ)*u+(act n i).θ*u' ≤ 512*(β^2+β*‖w-v‖)
  unfold u' u
  linarith only [mul_le_mul_of_nonneg_left ((act n i).time_ge.trans hτ) hβ.le,
    sq_nonneg β,mul_nonneg hβ.le (norm_nonneg (w-v))]

theorem adjusted_budget {v w Y : Triple} {l : Plan} (m : ℕ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hd : ∀ k ≤ l.length, ‖Y + delta w (l.take k)‖ ≤ 14) (t : ℝ) (x : Tracked) :
    (walk (moves m l) x).Budget
      (fun y => ‖adjusted v (Y+delta w l) (t+Move.duration (moves m l)) (meshSize m) y -
        adjusted v Y t (meshSize (m+l.length)) x‖)
      (l.length*(meshSize m ^ 2 + meshSize m * ‖w-v‖)) := by
  induction l generalizing Y t x with
  | nil =>
    have he : delta w [] = 0 := by ext; simp [delta]
    simp [he,moves,Move.duration,walk,Law.Budget,Law.expect]
  | cons i l ih =>
    let a := act (m+l.length) i
    let Y' := Y + (unit i - w)
    have h₁ : Y + delta w (i::l) = Y'+delta w l := by
      rw [delta_cons,← add_assoc]
    have hd' (k : ℕ) (hk : k ≤ l.length) : ‖Y' + delta w (l.take k)‖ ≤ 14 := by
      have h := hd (k+1) (by simpa using hk)
      rw [List.take_succ_cons,delta_cons,← add_assoc] at h
      exact h
    have hy : ‖Y'‖ ≤ 14 := by
      have he : delta w [] = 0 := by ext; simp [delta]
      simpa [he] using hd' 0 (Nat.zero_le _)
    have hs : meshSize (m+(i::l).length) = a.θ := by
      simp only [a,act,meshSize,List.length_cons,Nat.cast_add,Nat.cast_succ]
      ring
    have h₂ := trial_budget (Nat.le_add_right m l.length) hv hw (i := i) (Y := Y) hy t x
    rw [moves,walk,h₁,hs,Move.duration,← add_assoc t,List.length_cons,Nat.cast_succ,
      add_mul,one_mul,add_comm ((l.length:ℝ)*_)]
    exact h₂.bind (g := fun y z =>
      ‖adjusted v (Y'+delta w l) (t+a.time+Move.duration (moves m l)) (meshSize m) z -
        adjusted v Y' (t+a.time) (meshSize (m+l.length)) y‖)
      (ih hd' (t+a.time))
      (fun y z => le_trans (norm_sub_le_norm_sub_add_norm_sub _
        (adjusted v Y' (t+a.time) (meshSize (m+l.length)) y) _) (add_comm _ _).le)

theorem reliable_halving {v w : Triple} {l : Plan}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hl : 1 ≤ l.length) (hd : Discrepancy l w 14) :
    Reliable v (halving l) (2/l.length + ‖w-v‖) := by
  let m := l.length-1
  have hp : (0:ℝ) < l.length := by exact_mod_cast hl
  have hβ : meshSize m = 1/(l.length:ℝ) := by
    rw [meshSize,show (m:ℝ)+1 = l.length by unfold m;rw [Nat.cast_sub hl,Nat.cast_one,sub_add_cancel]]
  intro t x
  have h₁ := adjusted_budget (l := l) (Y := 0) m hv hw
    (fun k hk => by rw [zero_add]; exact delta_bound hd k hk) t x
  have hz : adjusted v 0 t (meshSize (m+l.length)) x = offset v t x := by
    have he : gain 0 (unit x.pos.out+v) = 0 := by ext; simp [gain]
    rw [adjusted,he,smul_zero,sub_zero]
  rw [hz,zero_add] at h₁
  have he : (2:ℝ)/l.length + ‖w-v‖ =
      l.length*(meshSize m ^ 2 + meshSize m * ‖w-v‖)+meshSize m := by
    rw [hβ]
    field_simp
    ring
  rw [he]
  apply h₁.increase (mesh_pos _).le
  intro y
  let s := t+Move.duration (moves m l)
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _
    (adjusted v (delta w l) s (meshSize m) y) _)
  rw [add_comm _ (512*_)]
  apply add_le_add _ le_rfl
  change ‖offset v s y - adjusted v (delta w l) s (meshSize m) y‖ ≤ _
  rw [adjusted,sub_sub_cancel,norm_smul,norm_of_nonneg (mesh_pos _).le,mul_comm 512]
  apply mul_le_mul_of_nonneg_left _ (mesh_pos _).le
  apply le_trans (gain_le _ _)
  have h₂ : ‖delta w l‖ ≤ 14 := by simpa using delta_bound hd l.length le_rfl
  have h₃ : ‖unit y.pos.out+v‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [Move.unit_le y.pos.out])
  linarith only [mul_le_mul h₂ h₃ (norm_nonneg _) (by norm_num)]

end Targets
end BorderRank.Steering
