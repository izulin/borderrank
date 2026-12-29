import BorderRank.TripodPacking
import BorderRank.Rectangle

/-! Appendix G. A change in the third side changes the second and
third leg dimensions by the same factor. The spacing rule becomes
a lower bound on the change of log width. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {n : ℕ}

theorem width_step {g Q p : ℝ} (pq : 0 < Q) (pp : 0 < p)
    {x y a b : ℝ} (px : 0 < x) (py : 0 < y) (pa : 0 < a) (pb : 0 < b)
    (w : log y ≤ log x) (ratio : log a - log b = p*(log x - log y))
    (step : log (16*Q) ≤ (1-p)*g*(log x-log y)) :
    16*Q * (max 1 (a/b))^g * y^g ≤ x^g := by
  have d : b ≤ a := (log_le_log_iff pb pa).mp
    (by linarith only [ratio,mul_nonneg pp.le (sub_nonneg.mpr w)])
  rw [max_eq_right ((one_le_div pb).mpr d)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_div pa.ne' pb.ne',ratio,log_rpow py,log_rpow px]
  linarith

theorem width_weight (s : Contact K h) {a b : ℕ} {w : Fin n → ℕ} {g Q : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pw : ∀ i, 0 < w i) (pq : 0 < Q)
    (N : ℕ) (pn : 0 < N)
    (step : ∀ i j : Fin n, i.val = j.val+1 →
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log (16*Q) ≤ (1-(h.Y+h.Z))*g*(log (w i:ℝ)-log (w j:ℝ))) :
    Weighted Q g (fun i => s.f (mm K a b (w i))) (fun i => ((N:ℝ)*w i)^g) := by
  intro i j e
  have pi := pw i
  have pj := pw j
  obtain ⟨le,hstep⟩ := step i j e
  refine width_step pq (add_pos h.Ypos h.Zpos) (by positivity) (by positivity)
    (s.mm_pos pa pb pi) (s.mm_pos pa pb pj) ?_ ?_ ?_
  · rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith
  · rw [contact_formula s pa pb pi,contact_formula s pa pb pj,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    ring
  rw [log_mul (show (N:ℝ) ≠ 0 by positivity) (by positivity),log_mul (show (N:ℝ) ≠ 0 by positivity) (by positivity)]
  linarith

/-- The unbatched third-side grid. -/
theorem width_grid [Infinite K] (s : Contact K h) {a b : ℕ} {w : Fin n → ℕ}
    (pa : 0 < a) (pb : 0 < b) (pw : ∀ i, 0 < w i)
    (step : ∀ i j : Fin n, i.val = j.val+1 →
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log 16 ≤ (1-(h.Y+h.Z))*h.Y*(log (w i:ℝ)-log (w j:ℝ)) ∧
      log 16 ≤ (1-(h.Y+h.Z))*h.Z*(log (w i:ℝ)-log (w j:ℝ))) :
    ∑ i, s.f (mm K a b (w i))/(br (mm K a b (w i)):ℝ) ≤ 4 := by
  let T := fun i => mm K a b (w i)
  have target (i) : batch (br (T i)) (unitTensor K 1) ⊵ T i := by
    apply Deg.trans _ (realizes _)
    refine Deg.select (fun i => (i,0)) (fun i => (i,0)) (fun i => (i,0)) ?_
    intro i j k
    simp
  have u := share s (unitTensor K 1) T (fun i => br (T i)) (fun i => s.f (T i))
    (fun _ => ((a:ℝ)*b)^h.X) (fun i => ((b:ℝ)*w i)^h.Y) (fun i => ((a:ℝ)*w i)^h.Z)
    1 target (fun _ => le_rfl) (fun i => s.mm_pos pa pb (pw i))
    (fun i => by simp [T,mm]) (fun i => by simp [T,mm]) (fun i => by simp [T,mm])
    (fun i => by simpa [T,center,mm] using (s.mm_center pa pb (pw i)).le)
    (width_weight s pa pb pw zero_lt_one b pb
      (fun i j e => ⟨(step i j e).1,by simpa using (step i j e).2.1⟩))
    (width_weight s pa pb pw zero_lt_one a pa
      (fun i j e => ⟨(step i j e).1,by simpa using (step i j e).2.2⟩))
  simpa only [s.diag,Nat.cast_one,mul_one] using u

end BorderRank.Tripod.Sharing
