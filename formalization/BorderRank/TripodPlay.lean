import BorderRank.Play
import BorderRank.SteeringMartingaleCuts

/-! Turning finite schedules of integer decrements into admissible plays. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Walk Steering GoodPath Targets
variable {J M : ℕ} {m : ℕ → ℕ} {c : Triple} {a b d : Size} {x : Position}
  {as bs : List Move}

/-- A list of moves is admissible if each decrease is an integer number of
length units of the targeted polynomial and its probability has the
corresponding reciprocal denominator. -/
inductive Ready : Size → Size → List Move → Prop where
  | nil (a : Size) : Ready a a []
  | cons {a b : Size} {j : Leg} {p r : ℕ} {as : List Move}
      (pos : ∀ i, 0 < a i) (len : (p+1)*r+1 = a 0+a 1+a 2)
      (next : Ready a b as) :
      Ready (change a j (a j+r)) b (act p j :: as)

theorem Ready.play (h : Ready a b as) (f : Position → ℝ)
    (ok : (Move.run as x).All (fun y => Play J M m c b y (f y))) :
    Play J M m c a x ((Move.run as x).expect f) := by
  induction h generalizing x with
  | nil => exact ok
  | cons pos len _ ih =>
    exact Play.split pos len (ih ok.1) (ih ok.2)

theorem Ready.append (h : Ready a b as) (h' : Ready b d bs) : Ready a d (as++bs) := by
  induction h with
  | nil => exact h'
  | cons pos len _ ih => exact .cons pos len (ih h')

theorem ready_moves {p r : ℕ} {l : Plan}
    (hb : Profile ((p+1)*r) b) (diff : ∀ i, a i = b i + l.count i*r) :
    Ready a b (moves p l) := by
  induction l generalizing a with
  | nil =>
    have e : a = b := funext (by simpa using diff)
    rw [e]
    exact Ready.nil b
  | cons j l ih =>
    let u := fun i => b i + l.count i*r
    have e : a = change u j (u j+r) := by
      funext i
      rw [diff, List.count_cons]
      by_cases eq : j = i
      · subst i
        simp [change,u,add_mul,add_assoc]
      · simp [change,u,eq,Ne.symm eq]
    have hlen : (p+l.length+1)*r+1 = u 0 + u 1 + u 2 := by
      rw [← Fin.sum_univ_three]
      simp only [u,sum_add_distrib,← sum_mul,Targets.total_count,hb.2]
      ring
    rw [e,moves]
    exact .cons (fun i => Nat.add_pos_left (hb.1 i) _) hlen (ih (fun _ => rfl))

theorem ready_halving {r n : ℕ} {l : Plan} (hn : 1 ≤ n) (hl : l.length = n)
    (hb : Profile (n*r) b) (diff : ∀ i, a i = b i + l.count i*r) :
    Ready a b (halving l) := by
  apply ready_moves _ diff
  rw [hl,Nat.sub_add_cancel hn]
  exact hb

end BorderRank.Tripod.Capped
