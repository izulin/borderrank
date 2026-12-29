import BorderRank.LineDrift
import BorderRank.ExceptionalOpening
import BorderRank.ExceptionalRoster
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
open Tripod.Walk Tripod.Capped GoodPath Filter
variable {a : ℕ} {R c U t : ℝ} {S : Finset ℕ} {w : ℕ → ℝ} {j : ℕ → ℕ}

def Success : Prop :=
  ∀ {k a : ℕ} {R c U t γ : ℝ} {S : Finset ℕ} {w : ℕ → ℝ} {j : ℕ → ℕ} {H : Arms}
    (f : Cloud k a R c U H (1,γ) t S (fun i => (1,w i)) j)
    (_ : Implements f.toWindow) (r : Roster k), r.S = S →
    (∀ l, r.T l = need k H (target (start k a (1,γ)) t) (logs (1,w l) (j l)) ∧
      r.m l = aimAt H (target (start k a (1,γ)) t) (logs (1,w l) (j l))) →
    ∀ (m : Histogram f.patch.dir (Stop.slots k)), Weight (direction γ) →
    10^9 ≤ log (poly k) →
    Trial H k 7000 (Planar.scalar k) c U 1 (Planar.cert S (fun i => (1,w i)) j)
      (target (start k a (1,γ)) t) (m.lens (rounds k*halvings k)) first
      (exp (Line.threshold k r.ν (direction γ)))

theorem line_power (p : 1/2 < γ) :
    power (direction γ) = 1/(2*max 1 γ) := by
  have l : 0 < γ := by linarith
  unfold power direction
  rcases le_total 1 γ with h|h
  · rw [max_eq_right h,min_eq_left];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [max_eq_left h,mul_one,min_eq_right];exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem hit (go : Success)
    (f : Cloud k a R c U H (1,γ) t S (fun i => (1,w i)) j)
    (imp : Implements f.toWindow) (hs : 1 ≤ S.card) (p : 1/2 < γ)
    (large : 10^9 ≤ log (poly k)) :
    Hit H k 7000 c U 1 (Planar.cert S (fun i => (1,w i)) j) (target (start k a (1,γ)) t)
      (Stop.level S.card (2*max 1 γ) 1) := by
  obtain ⟨r,es,em⟩ := roster f imp hs
  have pos : 0 < γ := by linarith
  have wt : Weight (direction γ) := ⟨by unfold direction;positivity,
    (div_le_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨m⟩ := histogram (g:=f.patch.dir) f.room.slots_le
  have e := m.profile (rounds k*halvings k)
  have tr := go f imp r es em m wt large
  refine ⟨f.toWindow.goal.1,Planar.scalar k,_,Nat.succ_pos _,e.1,?_,
    f.room.toLarge.init_slots.trans (exp_le_exp.mpr f.toWindow.goal.2),?_⟩
  · rw [← Fin.sum_univ_three];exact e.2.le
  have ps : (0:ℝ) < S.card := by exact_mod_cast hs
  rw [Line.threshold,r.count,es,line_power p,exp_sub,exp_sub,exp_log (radius_pos _),
    show 7000*log (poly k) = log (poly k^7000) by rw [log_pow];norm_num,
    exp_log (pow_pos (poly_pos _) _),← div_mul_eq_div_div] at tr
  rw [Stop.level,div_one,rpow_def_of_pos ps,mul_comm (log _)]
  exact tr
end BorderRank.Exceptional.Line
