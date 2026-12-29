import BorderRank.TripodStop
import BorderRank.SteeringMartingaleHalving

/-! A finite optimal stopping problem on the actual polynomial moves.
The polynomial sizes are integral. The log gains are never rounded.
The decoder clears every wire and space denominator simultaneously. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Walk Real Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {J M : ℕ} {m : ℕ → ℕ} {c : Triple} {a w b : Size} {x : Position}

def logDim (x : Position) (i : Leg) := x.gain (i+1) + x.gain (i+2)

def asState (x : Position) : State := ⟨x.out, logDim x, 0, 0,0,0⟩

inductive Play (J M : ℕ) (m : ℕ → ℕ) (c : Triple) : Size → Position → ℝ → Prop where
  | miss (a : Size) (x : Position) : Play J M m c a x 0
  | stop {a : Size} {x : Position} {i : ℕ} :
      i ∈ Finset.Ico J (J+M) → (∀ k, k ≠ x.out → m i ≤ a k) →
      (∀ k, logDim x k + (i:ℝ)*log 4 ≤ c k) →
      Play J M m c a x (exp (price symmetric (logDim x)+rate*i))
  | weaken {a : Size} {x : Position} {v u : ℝ} :
      v ≤ u → Play J M m c a x u → Play J M m c a x v
  | split {a : Size} {x : Position} {j : Leg} {p r : ℕ} {v u : ℝ} :
      (∀ i, 0 < a i) → (p+1)*r+1 = a 0+a 1+a 2 →
      Play J M m c a ((Targets.act p j).advance x false) v →
      Play J M m c a ((Targets.act p j).advance x true) u →
      Play J M m c (change a j (a j+r)) x ((1-switch p)*v+switch p*u)

def clears (d : ℕ) (b : Size) := ∀ i, d ∣ b i

theorem clear_space {d p : ℕ} (h : clears ((p+2)*d) b) (i : Leg) :
    ∃ f g : Size, Part i (1-switch p) b f ∧ Part i (switch p) b g ∧
      clears d f ∧ clears d g := by
  choose a ha using h
  let g := fun k => if k=i then b i else d*a k
  let f := fun k => if k=i then b i else (p+1)*g k
  have eq (k : Leg) (ne : k ≠ i) : b k = (p+2)*g k := by
    simp only [g,ite_eq_right ne]
    rw [ha];ring
  have u : clears d g := by
    intro k
    unfold g;split
    · rw [ha];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact dvd_mul_right _ _
  refine ⟨f,g,⟨by simp [f],?_⟩,⟨by simp [g],?_⟩,?_,u⟩
  · intro k ne
    rw [show f k = (p+1)*g k by simp [f,ne],eq k ne,switch]
    push_cast;field_simp;ring
  · intro k ne
    rw [eq k ne,switch]
    push_cast;field_simp
  intro k
  unfold f;split
  · rw [ha];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_of_dvd_right (u _) _

theorem mask (i : Leg) (r : Bool) (k : Leg) :
    (if Move.active (k+1) (ahead i r) (ahead i (!r)) then (1:ℝ) else 0) +
    (if Move.active (k+2) (ahead i r) (ahead i (!r)) then (1:ℝ) else 0) =
      if k=i then 0 else 1 := by
  fin_cases i <;> fin_cases k <;> cases r <;> norm_num [Move.active,ahead,Fin.add_def]

theorem log_step (p : ℕ) (r z : Bool) (i : Leg) (t : Triple) (k : Leg) :
    logDim ((Targets.act p (ahead i r)).advance ⟨ahead i (!r),t⟩ z) k =
      logDim ⟨ahead i (!r),t⟩ k +
        (if k=i then 0 else if z then (Targets.act p i).time else 2*(Targets.act p i).time) := by
  have h := mask i r k
  unfold logDim Move.advance
  simp only [Targets.act] at *
  unfold Move.time
  by_cases a : Move.active (k+1) (ahead i r) (ahead i (!r)) <;>
    by_cases b : Move.active (k+2) (ahead i r) (ahead i (!r)) <;>
    simp only [a,b,ite_true,ite_false] at h ⊢ <;> by_cases e : k=i <;> simp only [e,ite_true,ite_false] at h ⊢ <;>
    linarith

theorem split_fit {f : Size} {i : Leg} {p : ℕ} {t : Triple} {r z : Bool}
    (fit : Fits c (asState ⟨ahead i (!r),t⟩) (dim (change w i ((p+1)*w i))) b)
    (pr : Part i (if z then switch p else 1-switch p) b f) :
    Fits c (asState ((Targets.act p (ahead i r)).advance ⟨ahead i (!r),t⟩ z))
      (dim (change w i ((if z then 1 else p+2)*w i))) f := by
  intro k
  have h := fit k
  unfold asState at *
  simp only [log_step,dim_change] at h ⊢
  by_cases e : k=i
  · subst k;simpa [pr.shared] using h
  simp only [ite_eq_right e,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
  have et : exp (Targets.act p i).time = (p+2:ℝ)/(p+1) := by
    unfold Move.time
    rw [exp_neg,exp_log (by exact sub_pos.mpr (Targets.act p i).hi)]
    simp only [Targets.act]
    rw [show 1-1/((p:ℝ)+2) = (p+1)/(p+2) by field_simp;ring,inv_div]
  rw [pr.other k e,exp_add]
  cases z
  · simp only [Bool.false_eq_true,ite_false,two_mul,exp_add,et,switch]
    push_cast
    field_simp at h ⊢
    linear_combination ((p:ℝ)+1)*h
  · simp only [ite_true,et,switch]
    push_cast
    field_simp at h ⊢
    linarith

theorem clears.reduce {d e : ℕ} (h : clears d b) (t : e ∣ d) : clears e b :=
  fun i => dvd_trans t (h i)

theorem clears.multiply {d e : ℕ} (h : clears d b) (i : Leg) :
    clears d (change b i (e*b i)) := by
  intro k
  unfold change
  split
  · exact dvd_mul_of_dvd_right (h i) _
  · exact h k

theorem unpack {p d : ℕ} (h : clears ((p+1)*d) w) (hw : Positive w) (i : Leg) :
    ∃ v : Size, w = change v i ((p+1)*v i) ∧ clears d v ∧ Positive v := by
  obtain ⟨l,hl⟩ := h i
  let v := change w i (d*l)
  have e : w i = (p+1)*v i := by simp [v,change,hl,mul_assoc]
  refine ⟨v,?_,?_,?_⟩
  · funext k
    by_cases a : k=i
    · subst k;simpa [change] using e
    simp [change,a,v]
  · intro k
    unfold v change
    split
    · exact dvd_mul_right _ _
    exact dvd_trans (dvd_mul_left _ _) (h k)
  intro k
  by_cases a : k=i
  · subst k
    exact Nat.pos_of_mul_pos_left (show 0 < (p+1)*v i by rw [← e];exact hw i)
  simpa [v,change,a] using hw k

theorem paid_stop (pw : Positive w) (pb : Positive b)
    (fit : Fits c (asState x) (dim w) b)
    {i : ℕ} (hi : i ∈ Finset.Ico J (J+M)) (hm : ∀ k, k ≠ x.out → m i ≤ a k)
    (h : ∀ k, logDim x k + (i:ℝ)*log 4 ≤ c k) :
    Tree J M m a w x.out b
      (exp (price symmetric (logDim x)+rate*i) / Walk.cost symmetric (roundCap c)) := by
  have f : Fits c ⟨x.out,fun k => logDim x k + (i:ℝ)*log 4,0,0,0,0⟩
      (fun k => 4^i*dim w k) b := by
    intro k
    dsimp only
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<4),← mul_assoc,
      show (b k:ℝ)*exp (logDim x k) = _ from fit k]
    push_cast; ring
  have e := fit.cost_eq symmetric
  change Walk.cost symmetric b * exp (price symmetric (logDim x)) = _ at e
  refine Tree.weaken ?_ (.stop hi hm pw le_rfl (f.terminal h))
  rw [exp_add,div_le_div_iff₀ (cost_pos _ (roundCap_pos _)) (cost_pos _ pb)]
  exact le_of_eq (by linear_combination exp (rate*i) * e)

theorem skipped (p : ℕ) (x : Position) (z : Bool) :
    (Targets.act p x.out).advance x z = x := by
  have ne : ∀ i j, ¬Move.active i j j := by
    intro i j
    unfold Move.active
    fin_cases i <;> fin_cases j <;> decide
  simp [Move.advance,Targets.act,ne]

theorem implement {y : ℝ} (h : Play J M m c a x y) :
    ∃ d : ℕ, 0 < d ∧ ∀ (w b : Size), Positive w → Positive b → clears d w → clears d b →
      Fits c (asState x) (dim w) b →
      Tree J M m a w x.out b (y/Walk.cost symmetric (roundCap c)) := by
  induction h with
  | miss a x =>
    refine ⟨1,one_pos,?_⟩
    intro w b _ _ _ _ _
    rw [zero_div];exact Tree.miss _ _ _ _
  | stop i h t =>
    exact ⟨1,one_pos,fun _ _ pw pb _ _ fit => paid_stop pw pb fit i h t⟩
  | weaken e _ ih =>
    obtain ⟨d,pd,h⟩ := ih
    exact ⟨d,pd,fun w b pw pb cw cb fit => Tree.weaken
      (div_le_div_of_nonneg_right e (cost_pos _ (roundCap_pos _)).le) (h w b pw pb cw cb fit)⟩
  | @split a x j p r v u ha l _ _ left right =>
    obtain ⟨d,pd,dl⟩ := left
    obtain ⟨e,pe,dr⟩ := right
    let D := (p+1)*(p+2)*(d*e)
    have dv : d ∣ D := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have ev : e ∣ D := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    refine ⟨D,by unfold D;positivity,?_⟩
    intro w b pw pb cw cb fit
    by_cases jx : j=x.out
    · subst j
      simp only [skipped] at dl dr
      have l := dl w b pw pb (cw.reduce dv) (cb.reduce dv) fit
      have t := dr w b pw pb (cw.reduce ev) (cb.reduce ev) fit
      apply Tree.crop (a' := a) (w' := w) _ le_rfl
      · rcases le_total u v with lt|lt
        · apply Tree.weaken _ l
          apply div_le_div_of_nonneg_right _ (cost_pos _ (roundCap_pos _)).le
          have po : 0 ≤ switch p := by unfold switch;positivity
          linarith only [mul_le_mul_of_nonneg_left lt po]
        · apply Tree.weaken _ t
          apply div_le_div_of_nonneg_right _ (cost_pos _ (roundCap_pos _)).le
          have po : switch p ≤ 1 := (div_le_one (by positivity : 0 < (p:ℝ)+2)).mpr (by linarith)
          linarith only [mul_le_mul_of_nonneg_left lt (sub_nonneg.mpr po)]
      intro k ne
      simp [change,ne]
    obtain ⟨i,f,hj,hx⟩ := permutation j x.out (Ne.symm jx)
    subst j
    obtain ⟨o,t⟩ := x
    dsimp only at hx
    subst o
    have da : (p+1)*(d*e) ∣ D := by unfold D;rw [mul_right_comm];exact dvd_mul_right _ _
    have db : (p+2)*(d*e) ∣ D := by unfold D;rw [mul_assoc];exact dvd_mul_left _ _
    obtain ⟨w',hw,cc,pp⟩ := unpack (cw.reduce da) pw i
    subst w
    obtain ⟨f₁,f₂,pr,pq,c₁,c₂⟩ := clear_space (cb.reduce db) i
    have ll := split_fit (z := false) fit pr
    have rr := split_fit (z := true) fit pq
    simp only [Bool.false_eq_true,ite_false] at ll
    simp only [ite_true,change_same] at rr
    have pl : 0 < switch p := by unfold switch;positivity
    have ps : switch p < 1 := (div_lt_one (by positivity : 0 < (p:ℝ)+2)).mpr (by linarith)
    have e₁ := dl _ _ (pp.scale i (show 0 < p+2 by omega)) (pr.pos (by linarith) pb)
      ((cc.multiply i).reduce (dvd_mul_right _ _)) (c₁.reduce (dvd_mul_right _ _)) ll
    have e₂ := dr _ _ pp (pq.pos pl pb) (cc.reduce (dvd_mul_left _ _)) (c₂.reduce (dvd_mul_left _ _)) rr
    have u : a (ahead i f) + a (ahead i (!f)) + a i = a 0+a 1+a 2 := by
      fin_cases i <;> cases f <;> simp [ahead] <;> omega
    have z := ha i
    rw [add_div,mul_div_assoc,mul_div_assoc (switch p)]
    exact Tree.split (t := a i-1) (by omega) (by omega) pr pq e₁ e₂

end BorderRank.Tripod.Capped
