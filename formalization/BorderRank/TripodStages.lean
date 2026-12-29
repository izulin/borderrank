import BorderRank.TripodWindows

/-! # Appendix A. From placed open tensors to a complete finite run. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {s : Contact K h}
variable {R : Type} [Fintype R] [DecidableEq R] {m l n J k : ℕ}
variable {z : Placement s} {B : ℝ}

def Stage (z : Placement s) (B : ℝ) (k J : ℕ) (g : ℝ) (f : Finset R)
    (d : Index R m → ℕ) :=
  ∀ (D : Bundle K d) (a : Index R m → ℝ) (b : ℝ), 0 < s.f (close D) → Valid g f a →
    Budget z D a (rad g f) b →
    Run m J B k f.card (Fintype.card (Index R m))
      (logb 2 (s.f (close D)) - (b - Fintype.card (Index R m)*B))

theorem stages (mp : 0 < m) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    (hg : 0 < gamma h l) (hu' : gamma h l ≤ 0.0001)
    (scale : (l:ℝ)*h.sigma*gamma h l^2 = 1)
    (hj : (J:ℝ) = bits (m/2)) (A : Aux s m l)
    (finish : Stage (R:=R) (m:=m) z B k J (gamma h l) ∅ (fun _ => n))
    (f : Finset R) : Stage (m:=m) z B k J (gamma h l) f (depth l n f) := by
  induction f using Finset.induction_on with
  | empty =>
    have e : depth (R:=R) (m:=m) l n ∅ = fun _ => n := by funext; simp [depth]
    rw [e]
    exact finish
  | @insert r f hr ih =>
    obtain ⟨pull⟩ := new_pull m l n f r hr
    obtain ⟨P,lp⟩ := A.left
    obtain ⟨M,lm⟩ := A.right
    intro D a b price valid bd
    let shifts (w : ℕ → Fin J → Site) (i : Fin J) : Equiv.Perm (Pieces m) := shiftAt (row w i)
    let F (w : ℕ → Fin J → Site) := s.f (close (full D pull P M (shifts w)))
    let U (w : ℕ → Fin J → Site) (i j : Fin J) := s.f (close (mixed D pull P M
      (shifts w i) (shifts w j)))
    rw [card_insert_of_notMem hr]
    refine Run.group (l:=(l:ℝ)) price rfl F U (fun w => increase s D A pull P M lp lm hj
      price (shifts w)) ?_ ?_
    · intro w pos
      have next := ih _ _ _ pos (adjust_valid hg.le valid hr (stay m))
        (full_budget z mp hu hv hg hu' scale hj hr valid bd A P M lp lm (shifts w)
          (pull:=pull))
      convert next using 1
      unfold F
      ring!
    · intro w i j _ pos
      have next := ih _ _ _ pos (adjust_valid hg.le valid hr (path (row w i) (row w j)))
        (mixed_budget z mp hg scale hr valid bd A P M lp lm w i j (pull:=pull))
      convert next using 1
      unfold U
      ring!

theorem count (R : Type) [Fintype R] (m : ℕ) :
    Fintype.card (Index R m) = 21*m*Fintype.card R := by
  simp only [Index,Copy,Fintype.card_prod,Fintype.card_fin]
  ring

structure Safe (r : ℝ) (a : R → ℝ) : Prop where
  low : ∀ k, 0.9999 ≤ a k-r
  high : ∀ k, a k ≤ 1

def Level (z : Placement s) (B : ℝ) (m J k : ℕ) (r : ℝ) (R : Type)
    [Fintype R] [DecidableEq R] (n : ℕ) :=
  ∀ (D : Bundle K (fun _ : R => n)) (a : R → ℝ) (b : ℝ), 0 < s.f (close D) → Safe r a →
    Budget z D a (fun _ => r) b →
    Run m J B k 0 (Fintype.card R)
      (logb 2 (s.f (close D)) - (b - Fintype.card R*B))

theorem all_groups (mp : 0 < m) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    (hg : 0 < gamma h l) (hu' : gamma h l ≤ 0.0001)
    (scale : (l:ℝ)*h.sigma*gamma h l^2 = 1)
    (hj : (J:ℝ) = bits (m/2)) (A : Aux s m l)
    (finish : Level z B m J k (gamma h l/2047) (Index R m) n) :
    Level z B m J (k+1) (gamma h l+gamma h l/2047) R (l+n) := by
  have done : Stage (R:=R) (m:=m) z B k J (gamma h l) ∅ (fun _ => n) := by
    intro D a b pos v bd
    have e : rad (m:=m) (R:=R) (gamma h l) ∅ = fun _ => gamma h l/2047 := by
      funext; simp [rad]
    rw [e] at bd
    exact finish D a b pos ⟨fun i => by simpa [rad] using v.low i,v.high⟩ bd
  have step := stages mp hu hv hg hu' scale hj A done univ
  have e : depth (m:=m) l n (univ : Finset R) = fun _ => l+n := by funext; simp [depth]
  rw [e] at step
  intro D a b pos v bd
  let A' : Index R m → ℝ := fun i => a i.1
  have init : Valid (gamma h l) univ A' := by
    refine ⟨fun i => ?_,fun i => v.high i.1,fun r _ => ⟨a r,fun _ => rfl⟩⟩
    simpa [rad,A'] using v.low i.1
  have bb : Budget z (replicate D (Copy m)) A' (rad (gamma h l) univ) (21*m*b) := by
    intro x hx
    have ci := z.copies D x (init.inside hx)
    apply ci.trans
    have le (c : Copy m) : z.quote D (fun r => x (r,c)) ≤ b := by
      apply bd
      intro r
      simpa [A',rad] using hx (r,c)
    refine le_trans (sum_le_sum (s:=univ) fun c _ => le c) ?_
    simp only [sum_const,card_univ,Copy,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  have eq : s.f (close (replicate D (Copy m))) = s.f (close D) ^ (21*m) := by
    rw [close_replicate,many_price]
    simp [Copy,Nat.mul_comm]
  have fp : 0 < s.f (close (replicate D (Copy m))) := by rw [eq]; exact pow_pos pos _
  have result := step _ _ _ fp init bb
  rw [eq,logb_pow,count,card_univ] at result
  apply Run.replicate
  convert result using 1
  push_cast
  ring

theorem levels (z : Placement s) (B : ℝ) (mp : 0 < m) (hu : h.t ≤ h.u)
    (hv : h.t ≤ h.v) (hj : (J:ℝ) = bits (m/2)) {D : ℝ} (hd : 1 ≤ D)
    (j k : ℕ) (forms : ∀ t < k, Nonempty (Aux s m (lengthAt h.sigma D (j+t))))
    (R : Type) [Fintype R] [DecidableEq R] (n : ℕ)
    (fits : ∑ t ∈ range k, lengthAt h.sigma D (j+t) ≤ n) :
    Level z B m J k (room h D j) R n := by
  induction k generalizing R n j with
  | zero =>
    intro W a b pos v bd
    have hi : 0 ≤ room h D j := by
      have p := (scale_bounds h hd j).1
      unfold room
      positivity
    have f : Future a (fun _ => room h D j) a := fun _ => ⟨by linarith,le_rfl⟩
    have p : Inside a := fun i => ⟨by linarith [v.low i],v.high i⟩
    apply Run.done
    linarith only [z.supply W a p pos,bd a f]
  | succ k ih =>
    let l := lengthAt h.sigma D j
    have eq : (∑ t ∈ range k, lengthAt h.sigma D (j+1+t)) + l ≤ n := by
      rw [sum_range_succ'] at fits
      simpa only [l,Nat.add_zero,show ∀ t : ℕ, j+1+t=j+(t+1) from fun t => by omega] using fits
    have le : l ≤ n := le_trans (Nat.le_add_left _ _) eq
    obtain ⟨aux⟩ := forms 0 (Nat.zero_lt_succ _)
    have forms' (t : ℕ) (ht : t < k) : Nonempty (Aux s m (lengthAt h.sigma D (j+1+t))) := by
      rw [show j+1+t=j+(t+1) by omega]
      exact forms _ (Nat.succ_lt_succ ht)
    have tail := ih (j+1) forms' (Index R m) (n-l) (by omega)
    rw [room_succ] at tail
    obtain ⟨hg,up,scale⟩ := scale_bounds h hd j
    have result := all_groups mp hu hv hg up scale hj aux tail
    rw [show lengthAt h.sigma D j + (n-l) = n by unfold l; omega] at result
    rw [show room h D j = gamma h (lengthAt h.sigma D j) +
      gamma h (lengthAt h.sigma D j) / 2047 by unfold room; ring]
    exact result

end BorderRank.Tripod.Cycle
