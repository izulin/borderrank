import BorderRank.ExceptionalTree

/-! # Propagating a variable-size payoff through actual polynomial splits -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Real Steering
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms}
  {s : Contact K h} {c q : Triple} {a b : Size} {x : Position} {u v : ℝ}

theorem split (li : ∀ i, s.Li i) {j : Leg} {p r : ℕ}
    (ha : ∀ i, 0 < a i) (l : (p+1)*r+1 = a 0+a 1+a 2)
    (left : Yield s c q a ((Targets.act p j).advance x false) v)
    (right : Yield s c q a ((Targets.act p j).advance x true) u) :
    Yield s c q (change a j (a j+r)) x ((1-switch p)*v+switch p*u) := by
  have pl := switch_pos p
  have ps := switch_lt p
  have pn := sub_pos.mpr ps
  by_cases jx : j=x.out
  · subst j
    simp only [skipped] at left right
    have le (k) (hk : k ≠ x.out) : a k ≤ change a x.out (a x.out+r) k := by simp [change,hk]
    rcases le_total u v with lt|lt
    · exact (left.crop le).weaken (by linarith only [mul_le_mul_of_nonneg_left lt pl.le])
    · exact (right.crop le).weaken (by linarith only [mul_le_mul_of_nonneg_left lt pn.le])
  obtain ⟨d,pd,dl⟩ := left
  obtain ⟨e,pe,dr⟩ := right
  let D := (p+1)*(p+2)*(d*e)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro w b pw pb cw cb fit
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
  have ll := split_fit (z := false) (fits_eq.mp fit) pr
  have rr := split_fit (z := true) (fits_eq.mp fit) pq
  simp only [Bool.false_eq_true,ite_false] at ll
  simp only [ite_true,change_same] at rr
  have e₁ := dl _ _ (pp.scale i (show 0 < p+2 by omega)) (pr.pos pn pb)
    ((cc.multiply i).reduce (dvd_mul_right _ _)) (c₁.reduce (dvd_mul_right _ _)) (fits_eq.mpr ll)
  have e₂ := dr _ _ pp (pq.pos pl pb) (cc.reduce (dvd_mul_left _ _)) (c₂.reduce (dvd_mul_left _ _))
    (fits_eq.mpr rr)
  have tot : a (ahead i f) + a (ahead i (!f)) + a i = a 0+a 1+a 2 := by
    fin_cases i <;> cases f <;> simp [ahead] <;> omega
  have z := ha i
  have mean := split_mean s li (unitTensor K 1) w' (t := a i-1) (a:=a) (rev:=f) (r:=r)
      (by omega) (by omega) pr pq
  have less := mul_le_mul_of_nonneg_right mean (cost_pos h (roundCap_pos c)).le
  rw [add_mul,mul_assoc,mul_assoc (switch p)] at less ⊢
  exact (add_le_add (mul_le_mul_of_nonneg_left e₁ pn.le)
    (mul_le_mul_of_nonneg_left e₂ pl.le)).trans less

theorem run (li : ∀ i, s.Li i) {as : List Move} (h : Capped.Ready a b as) (f : Position → ℝ)
    (ok : (Move.run as x).All (fun y => Yield s c q b y (f y))) :
    Yield s c q a x ((Move.run as x).expect f) := by
  induction h generalizing x with
  | nil => exact ok
  | cons pos len _ ih => exact split li pos len (ih ok.1) (ih ok.2)

end BorderRank.Exceptional.Stop
