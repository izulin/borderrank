import BorderRank.TrackingPositions

/-! Integer polynomial lengths at the beginning of each halving.
The terminal triple is the vector of target counts with one extra
coefficient on leg zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking.Allowed
open Real Steering
variable {r : ℕ} (a : Allowed r) (u : ℕ)

def poly (u : ℕ) (i : Fin 3) := 2^u * a.val.count i + if i=0 then 1 else 0
def back (u : ℕ) (l : Targets.Plan) (i : Fin 3) := a.poly u i + 2^u*l.count i

theorem count : a.val.count 0 + a.val.count 1 + a.val.count 2 = r :=
  by simpa only [Fin.sum_univ_three] using (Targets.total_count a.val).trans a.property.1

theorem poly_size : size (a.poly u) = 2^u*r := by
  unfold size poly
  have e := congrArg (fun i => 2^u*i) a.count
  simp only [Nat.mul_add] at e
  norm_num
  omega

theorem poly_pos (hr : 0 < r) (i : Fin 3) : 0 < a.poly u i := by
  have b := a.property.2 i
  have e : 0 < a.val.count i := by omega
  unfold poly
  exact (Nat.mul_pos (by positivity) e).trans_le (Nat.le_add_right ..)

theorem back_size (l : Targets.Plan) (i : Fin 3) (hr : 0 < r) :
    ((r-1+l.length)+2)*2^u=size (a.back u (i::l)) := by
  have e := congrArg (fun t => 2^u*t) a.count
  have h := congrArg (fun t => 2^u*t) (Targets.total_count (i::l))
  simp only [Fin.sum_univ_three,List.length_cons,Nat.mul_add,mul_one] at e h
  rw [show r-1+l.length+2 = r+l.length+1 by omega,Nat.mul_comm,Nat.mul_add,Nat.mul_add,mul_one]
  unfold size back poly
  norm_num
  omega

theorem decrement (l : Targets.Plan) (i j : Fin 3) :
    a.back u (i::l) j = a.back u l j + if j=i then 2^u else 0 := by
  by_cases h : i=j
  · subst i
    simp [back,mul_add,add_assoc]
  simp [back,List.count_cons_of_ne h,Ne.symm h]

theorem whole : a.back u a.val = a.poly (u+1) := by
  funext i
  unfold back poly
  rw [pow_succ',Nat.mul_assoc]
  omega

theorem done : a.back u [] = a.poly u := by
  funext i
  simp [back]

theorem cash (i : Fin 3) : 2^u*(r/16) ≤ a.poly u i := by
  have t := a.property.2 i
  exact (Nat.mul_le_mul_left _ (show r/16 ≤ a.val.count i by omega)).trans (Nat.le_add_right ..)

end BorderRank.Tracking.Allowed
