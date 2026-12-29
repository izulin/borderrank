import BorderRank.ExceptionalLineValue
import BorderRank.ExceptionalReceive

/-! # Realizing the line stopping rule by the actual matrix-product splits -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {S : Finset ℕ} {v : ℕ → ℝ} {j : ℕ → ℕ}

theorem play (d : Drift) (f : Cloud k a R c U H (1,γ) t S (fun i => (1,v i)) j)
    (imp : Implements f.toWindow) (r : Roster k) (eS : r.S = S)
    (em : ∀ l, r.T l = need k H (target (start k a (1,γ)) t) (logs (1,v l) (j l)) ∧
      r.m l = aimAt H (target (start k a (1,γ)) t) (logs (1,v l) (j l)))
    (m : Histogram f.patch.dir (Stop.slots k)) (h : Weight (direction γ))
    (n i : ℕ) (ht : i+n=rounds k) (x : Position) :
    Trial H k 7000 (Planar.scalar k) c U 1 (Planar.cert S (fun i => (1,v i)) j)
      (target (start k a (1,γ)) t) (m.lens (n*halvings k)) x
      (r.value H (direction γ) i n x) := by
  induction n generalizing i x with
  | zero =>
    rw [Nat.add_zero] at ht
    rw [ht]
    exact .weaken (r.last h _ _) (.miss _ _)
  | succ n ih =>
    by_cases hv : 0 < r.value H (direction γ) i (n+1) x
    · have ok := r.safe h hv
      by_cases test : r.test i (atPoint H x)
      · exact .weaken (r.payout h H i (n+1) x) (receive f imp r eS em m ht test ok)
      obtain ⟨as,hr,e⟩ := imp.run m (n*halvings k) (r.grad i (atPoint H x))
        ((r.active i).slow r.toLarge _)
      rw [Nat.succ_mul]
      apply Trial.weaken (r.improve d h (by omega) test ok (e x) n)
      apply stages hr
      exact all_go _ (ih (i+1) (by omega))
    exact .weaken (le_of_not_gt hv) (.miss _ _)

theorem trial (d : Drift) (f : Cloud k a R c U H (1,γ) t S (fun i => (1,v i)) j)
    (imp : Implements f.toWindow) (r : Roster k) (eS : r.S = S)
    (em : ∀ l, r.T l = need k H (target (start k a (1,γ)) t) (logs (1,v l) (j l)) ∧
      r.m l = aimAt H (target (start k a (1,γ)) t) (logs (1,v l) (j l)))
    (m : Histogram f.patch.dir (Stop.slots k)) (h : Weight (direction γ))
    (large : 10^9 ≤ log (poly k)) :
    Trial H k 7000 (Planar.scalar k) c U 1 (Planar.cert S (fun i => (1,v i)) j)
      (target (start k a (1,γ)) t) (m.lens (rounds k*halvings k)) first
      (exp (threshold k r.ν (direction γ))) :=
  .weaken (r.initial_value h large H)
    (play d f imp r eS em m h (rounds k) 0 (Nat.zero_add _) first)

end BorderRank.Exceptional.Line
