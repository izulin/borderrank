import BorderRank.TripodOrientation

/-! # Appendix B. Realizing every fixed list by actual tensor comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Walk
open Real
universe u
variable {K : Type u} [Field K] {h : Arms}

def dim (w : Size) (i : Leg) :=
  if i=0 then w 1*w 2 else if i=1 then w 2*w 0 else w 1*w 0

theorem dim_pos {w : Size} (pos : Positive w) : Positive (dim w) := by
  intro i
  unfold dim
  split_ifs <;> exact Nat.mul_pos (pos _) (pos _)

theorem dim_change (w : Size) (i k : Leg) (a : ℕ) :
    dim (change w i (a*w i)) k = (if k=i then 1 else a) * dim w k := by
  rcases leg_cases i with rfl|rfl|rfl <;> rcases leg_cases k with rfl|rfl|rfl <;>
    norm_num [dim,change] <;> ring

theorem wire_price (s : Contact K h) {w : Size} (pos : Positive w) :
    cost h (dim w) = s.f (wire K w) := by
  rw [wire,← s.mm_center (pos 1) (pos 2) (pos 0)]
  simp only [center,mm,cost,dim,Fintype.card_prod,Fintype.card_fin]
  norm_num

theorem wire_dim (K : Type u) [Field K] (w : Size) :
    Fintype.card (wire K w).shape.X = dim w 0 ∧
    Fintype.card (wire K w).shape.Y = dim w 1 ∧
    Fintype.card (wire K w).shape.Z = dim w 2 := by
  unfold wire
  simp only [mm,dim,Fintype.card_prod,Fintype.card_fin]
  norm_num

/-- Both the wire denominator n+2 and the space denominator n+3
are cleared before the choice of the next target. -/
def reserve : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+2)*(n+3)*reserve n

theorem reserve_pos (n : ℕ) : 0 < reserve n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [reserve]; positivity

def Ready (n : ℕ) (w : Size) := ∀ i, reserve n ∣ w i

variable {n : ℕ} {w b x : Size} {i : Leg} {a : ℝ}

theorem Ready.down (r : Ready (n+1) w) : Ready n w :=
  fun k => dvd_trans (by rw [reserve]; exact dvd_mul_left _ _) (r k)

theorem Ready.scale (r : Ready n w) (i : Leg) (d : ℕ) :
    Ready n (change w i (d*w i)) := by
  intro k
  unfold change
  split <;> exact (by first | exact r k | exact dvd_mul_of_dvd_right (r _) _)

theorem Positive.scale (p : Positive w) (i : Leg) {d : ℕ} (hd : 0 < d) :
    Positive (change w i (d*w i)) := by
  intro k
  unfold change
  split <;> first | exact p k | exact Nat.mul_pos hd (p _)

theorem wire_split (r : Ready (n+1) w) (p : Positive w) (i : Leg) :
    ∃ v : Size, w = change v i ((n+2)*v i) ∧ Ready n v ∧ Positive v := by
  obtain ⟨d,hd⟩ := r i
  rw [reserve] at hd
  let v := change w i ((n+3)*reserve n*d)
  have ve : v i = (n+3)*reserve n*d := by simp [v,change]
  have vn : ∀ k, k ≠ i → v k = w k := by intro k ne; simp [v,change,ne]
  have eq : w i = (n+2)*v i := by rw [ve,hd]; ring
  refine ⟨v,?_,?_,?_⟩
  · funext k
    by_cases e : k=i
    · subst k; simp [change,← eq]
    · simp [change,e,vn k e]
  · intro k
    by_cases e : k=i
    · subst k
      rw [ve]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [vn _ e]; exact r.down _
  · intro k
    by_cases e : k=i
    · subst k
      have hi := p i
      rw [eq] at hi
      exact Nat.pos_of_mul_pos_left hi
    · rw [vn _ e]; exact p _

theorem split_space (r : Ready (n+1) b) (i : Leg) :
    ∃ x y : Size, Part i (1-theta n) b x ∧ Part i (theta n) b y ∧ Ready n x ∧ Ready n y := by
  have rd := r.down
  choose d hd using r
  let y : Size := fun k => if k=i then b i else (n+2)*reserve n*d k
  let x : Size := fun k => if k=i then b i else (n+2)*y k
  have eq (k : Leg) (ne : k ≠ i) : b k = (n+3)*y k := by
    rw [hd k]
    simp only [reserve,y,ite_eq_right ne]
    ring
  have q : Part i (theta n) b y := by
    refine ⟨by simp [y],?_⟩
    intro k ne
    rw [eq k ne,theta]
    push_cast
    field_simp
  have rr : Ready n y := by
    intro k
    unfold y
    split
    · exact rd _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨x,y,⟨by simp [x],?_⟩,q,?_,rr⟩
  · intro k ne
    have ex : x k = (n+2)*y k := by simp [x,ne]
    rw [eq _ ne,ex,theta]
    push_cast
    field_simp
    ring
  · intro k
    unfold x
    split
    · exact rd _
    · exact dvd_mul_of_dvd_right (rr _) _

def prob (n : ℕ) (e : Bool) := if e then theta n else 1-theta n
def factor (n : ℕ) (e : Bool) := if e then 1 else n+3

theorem ratio (n : ℕ) (e : Bool) :
    prob n e * exp ((2-bit e)*tau n) * ((n:ℝ)+2) = (factor n e : ℝ) := by
  have t : exp (tau n) = ((n:ℝ)+3)/(n+2) := exp_log (by positivity)
  cases e
  · simp only [prob,bit,factor,Bool.false_eq_true,ite_false,sub_zero]
    rw [two_mul,exp_add,t]
    unfold theta
    push_cast
    field_simp
    ring
  · norm_num [prob,bit,factor,t]
    unfold theta
    field_simp

theorem step_fits {c : Leg → ℝ} {s : State} {j : Leg} (r : Bool)
    (ne : s.o ≠ j) (hs : s.o ≠ i) (hj : j ≠ i)
    (fit : Fits c s (dim (change w i ((n+2)*w i))) b)
    (part : Part i (prob n r) b x) :
    Fits c (step n s (j,r)) (dim (change w i (factor n r*w i))) x := by
  intro k
  have hh := fit k
  rw [dim_change] at hh ⊢
  by_cases e : k=i
  · subst k
    simpa [part.shared,step,hit,hs,hj] using hh
  have pairs : s.o = k ∨ j = k := by
    by_contra! hf
    have : ∀ a b c d : Leg, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → False :=
      by decide
    exact this s.o j i k ne hs hj (Ne.symm hf.1) (Ne.symm hf.2) e
  simp only [ite_eq_right e,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hh ⊢
  dsimp only [step]
  rw [hit,ite_eq_left (And.intro ne pairs),mul_one,exp_add,part.other _ e]
  calc
    _ = prob n r * exp ((2-bit r)*tau n) * ((b k:ℝ)*exp (s.d k)) := by ring
    _ = _ := by rw [hh,← ratio n r]; ring

theorem change_same (w : Size) (i : Leg) : change w i (1*w i) = w := by
  funext k
  by_cases e : k=i <;> simp [change,e]

theorem output_fits {c : Leg → ℝ} {s : State} (fit : Fits c s (dim w) b) (r : Bool) :
    Fits c (step n s (s.o,r)) (dim w) b := by
  intro i
  simpa [step,hit] using fit i

theorem terminal (s : Contact K h) {c : Leg → ℝ} {t : State} (pw : Positive w)
    (pb : Positive b) (fit : Fits c t (dim w) b) :
    payoff h c t ≤ normalizedPhi s (node K (lengths []) w t.o) b * cost h (roundCap c) := by
  unfold payoff
  split
  · rename_i ok
    have d : node K (lengths []) w t.o ⊵ wire K w := by
      unfold node
      rcases leg_cases t.o with e|e|e <;> rw [e] <;>
        refine Deg.select (fun i => ((0 : Fin 1),i)) (fun j => ((0 : Fin 1),j)) (fun k => ((0 : Fin 1),k)) ?_ <;>
        intro i j k <;> exact one_mul _
    obtain ⟨dx,dy,dz⟩ := wire_dim K w
    have l := s.le_phi d (dx.le.trans (fit.terminal ok 0)) (dy.le.trans (fit.terminal ok 1))
      (dz.le.trans (fit.terminal ok 2))
    unfold normalizedPhi
    rw [div_mul_eq_mul_div,le_div_iff₀ (cost_pos h pb),mul_comm,fit.cost_eq,wire_price s pw]
    exact mul_le_mul_of_nonneg_right l (cost_pos h (roundCap_pos c)).le
  · exact mul_nonneg (normalized_nonneg ..) (cost_pos h (roundCap_pos c)).le

theorem theta_lt (n : ℕ) : theta n < 1 := by linarith [theta_le n]

/-- The leaf bound, propagated through all splits of a prescribed list. -/
theorem realize [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    (c : Leg → ℝ) (l : List Leg) (t : State) (pw : Positive w) (pb : Positive b)
    (rw : Ready l.length w) (rb : Ready l.length b)
    (fit : Fits c t (dim w) b) :
    fixed h c l t ≤ normalizedPhi s (node K (lengths l) w t.o) b * cost h (roundCap c) := by
  induction l generalizing w b t with
  | nil => exact terminal s pw pb fit
  | cons j l ih =>
    rw [fixed]
    simp only [List.length_cons] at rw rb
    by_cases e : t.o = j
    · subst j
      have ep : poly K (lengths (t.o :: l)) t.o = poly K (lengths l) t.o :=
        poly_output K _ _ _ fun k ne => by simp [lengths,ne]
      unfold node
      rw [ep]
      have r (u : Bool) := ih _ pw pb rw.down rb.down (output_fits (n:=l.length) fit u)
      have id (u : Bool) : (step l.length t (t.o,u)).o = t.o := by cases u <;> rfl
      simp only [id,node] at r
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (r false)
        (sub_nonneg.mpr (theta_one _))) (mul_le_mul_of_nonneg_left (r true)
        (theta_pos _).le)) (by ring_nf; exact le_rfl)
    obtain ⟨i,rev,hj,ho⟩ := permutation j t.o e
    obtain ⟨v,rfl,rv,pv⟩ := wire_split rw pw i
    obtain ⟨x,y,p,q,rx,ry⟩ := split_space rb i
    have diff := different i rev
    have hs : t.o ≠ i := by rw [ho]; exact Ne.symm diff.2.1
    have hj' : j ≠ i := by rw [hj]; exact Ne.symm diff.1
    have f0 := step_fits false e hs hj' fit p
    have f1 := step_fits true e hs hj' fit q
    change Fits _ _ (dim (change v i (1*v i))) _ at f1
    rw [change_same] at f1
    have lo := ih _ (pv.scale i (show 0 < l.length+3 by omega))
      (p.pos (sub_pos.mpr (theta_lt _)) pb) (rv.scale i _) rx f0
    have hi := ih _ pv (q.pos (theta_pos _) pb) rv ry f1
    have mean := binary_mean s li i rev l v p q
    rw [← hj,← ho] at mean
    have sum := add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr (theta_one l.length)))
      (mul_le_mul_of_nonneg_left hi (theta_pos l.length).le)
    apply sum.trans
    simp only [show (step l.length t (j,false)).o = t.o from rfl,
      show (step l.length t (j,true)).o = j from rfl,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right mean (cost_pos h (roundCap_pos c)).le

end BorderRank.Tripod.Walk
