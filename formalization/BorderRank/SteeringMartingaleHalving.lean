import BorderRank.SteeringMartingaleTrace
import BorderRank.SteeringMartingaleTargets
import BorderRank.SteeringMartingaleWire

/-! # The integer split list for one halving -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Targets
open Real

def act (m : ℕ) (i : Fin 3) : Move where
  target := i
  θ := 1/((m:ℝ)+2)
  lo := by positivity
  hi := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- The final polynomial length in mesh units is m+1. The ordinary
branch of the first split therefore has probability (m+n)/(m+n+1). -/
def moves (m : ℕ) : Plan → List Move
  | [] => []
  | i::l => act (m+l.length) i :: moves m l

theorem moves_length (m : ℕ) (l : Plan) : (moves m l).length = l.length := by
  induction l <;> simp [moves, *]

theorem moves_target (m : ℕ) (l : Plan) : (moves m l).map Move.target = l := by
  induction l <;> simp [moves,act, *]

theorem moves_append (m : ℕ) (l r : Plan) :
    moves m (l ++ r) = moves (m+r.length) l ++ moves m r := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.cons_append,moves,List.length_append,ih]
    rw [show m+(l.length+r.length) = m+r.length+l.length by omega]

theorem time (m : ℕ) (i : Fin 3) : (act m i).time = log ((m:ℝ)+2) - log ((m:ℝ)+1) := by
  rw [Move.time,act,show (1:ℝ)-1/(m+2:ℝ) = (m+1:ℝ)/(m+2:ℝ) by field_simp; ring,
    log_div (by positivity) (by positivity)]
  ring

theorem time_le (m : ℕ) (i : Fin 3) : (act m i).time ≤ 1/((m:ℝ)+1) := by
  rw [time,← log_div (by positivity) (by positivity)]
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  field_simp
  linarith

theorem duration (m : ℕ) (l : Plan) :
    Move.duration (moves m l) = log ((m:ℝ)+l.length+1) - log ((m:ℝ)+1) := by
  induction l with
  | nil => simp [moves,Move.duration]
  | cons i l ih =>
    rw [moves, Move.duration,ih,time,List.length_cons,Nat.cast_add,Nat.cast_succ,
      show (m:ℝ)+((l.length:ℝ)+1)+1 = m+l.length+2 by ring]
    ring

theorem mesh (m : ℕ) (l : Plan) :
    Move.meshCost (moves m l) ≤ (l.length:ℝ) * (1/((m:ℝ)+1))^2 := by
  induction l with
  | nil => simp [moves,Move.meshCost]
  | cons i l ih =>
    rw [moves,Move.meshCost,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((l.length:ℝ)*_)]
    apply add_le_add _ ih
    apply pow_le_pow_left₀ (Move.time_nonneg _)
    apply le_trans (time_le _ _)
    apply one_div_le_one_div_of_le (by positivity)
    simp

theorem hits (m : ℕ) (l : Plan) (i : Fin 3) :
    (l.count i:ℝ)/((m:ℝ)+l.length+1) ≤ Move.hits i (moves m l) := by
  induction l with
  | nil => simp [moves,Move.hits]
  | cons j l ih =>
    rw [moves,Move.hits,List.length_cons,Nat.cast_succ,List.count_cons,Nat.cast_add,
      add_div,add_comm]
    apply add_le_add _ (le_trans _ ih)
    · by_cases h : j=i
      · subst j
        simp only [act,beq_self_eq_true,ite_true,Nat.cast_one,Nat.cast_add]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      · simp [act,h]
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith

def halving (l : Plan) := moves (l.length-1) l

theorem duration_halving {l : Plan} (hl : 1 ≤ l.length) :
    Move.duration (halving l) = log 2 := by
  have hp : (0:ℝ) < l.length := by exact_mod_cast hl
  rw [halving,duration,Nat.cast_sub hl,Nat.cast_one,sub_add_cancel,
    show (l.length:ℝ)-1+l.length+1 = 2*l.length by ring,
    log_mul (by norm_num) hp.ne']
  ring

theorem mesh_halving {l : Plan} (hl : 1 ≤ l.length) :
    Move.meshCost (halving l) ≤ 1/(l.length:ℝ) := by
  have hp : (0:ℝ) < l.length := by exact_mod_cast hl
  apply le_trans (mesh _ _)
  rw [Nat.cast_sub hl,Nat.cast_one,sub_add_cancel]
  field_simp
  exact le_rfl

/-- The hypotheses of the wire-growth theorem follow from the concrete
integer move list. In each half the targeting mass is at least c/8. -/
theorem halving_occupancy {l : Plan} {z : Triple} {k : ℕ} (hl : l.length = 2*k)
    (hd : Discrepancy l z 14) {c : ℝ} (hc : ∀ i, c ≤ z i)
    (hk : 56 ≤ (k:ℝ)*c) :
    ∃ a b : List Move, halving l = a ++ b ∧
      (∀ i, c/8 ≤ Move.hits i a) ∧ (∀ i, c/8 ≤ Move.hits i b) := by
  have hp : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    subst k
    norm_num at hk)
  have hn : 1 ≤ l.length := by omega
  let m := l.length-1
  let x := l.take k
  let y := l.drop k
  have hx : x.length=k := by simp [x,hl]; omega
  have hy : y.length=k := by simp [y,hl]; omega
  have hm : m+1 = 2*k := by unfold m;omega
  have hm' : (m:ℝ)+1 = 2*k := by exact_mod_cast hm
  have hp' : (0:ℝ) < k := by exact_mod_cast hp
  refine ⟨moves (m+y.length) x,moves m y,?_,?_,?_⟩
  · rw [← moves_append]
    unfold x y
    rw [List.take_append_drop]
    rfl
  · intro i
    apply le_trans _ (hits _ _ _)
    rw [Nat.cast_add,hx,hy,show (m:ℝ)+k+k+1 = 4*k by linarith,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (occupancy hl hd hc hk i).1
  · intro i
    apply le_trans _ (hits _ _ _)
    rw [hy,show (m:ℝ)+k+1 = 3*k by linarith,le_div_iff₀ (by positivity)]
    apply le_trans _ (occupancy hl hd hc hk i).2
    linarith

end BorderRank.Steering.Targets
