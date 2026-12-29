import BorderRank.SteeringSplit
import BorderRank.SteeringMediants

/-!
The two outcomes of Lemma E.1, including their simultaneous multiplicities
and wire lengths. The relative loss 5/P pays for every integer rounding.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Farey
universe u

variable {H K p a b c r W P J V U : ℕ} {μ : ℝ} {F : Type u} [Field F]

theorem carry {A B : Tensor F} (T : Tensor F) (h : Deg (copies J A) (copies V B)) :
    Deg (copies J (T.prod A)) (copies V (T.prod B)) := by
  apply (independently J (Deg.swap ..)).trans
  apply (Deg.unassoc ..).trans
  apply (h.keep T).trans
  apply (Deg.assoc ..).trans
  exact independently _ (Deg.swap ..)

def batchOutcome (F : Type u) [Field F] (sw : Bool) (a b V H K P J : ℕ) (t : Farey) :=
  copies (t.take J) (block F sw a b (wire P ((V:ℝ) / t.total mass)) (H-4*P) (K+2*P))

theorem result [Infinite F] {t : Farey} (valid : t.Valid)
    (h : t.All (fun f => P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P))
    (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hV : P^3 ≤ V) (pos : 0 < t.total mass) (one : t.total mass ≤ 1)
    {S : Type} [Fintype S] (g : S → Band H 0) (hc : t.All (covers g)) (J : ℕ)
    (sw : Bool) (a b : ℕ) :
    Deg (copies J (piece F sw a b V K g)) (batchOutcome F sw a b V H K P J t) := by
  have hB : (P:ℝ)^3 ≤ (V:ℝ)/t.total mass :=
    (by exact_mod_cast hV : (P:ℝ)^3 ≤ V).trans (le_div_self (by positivity) pos one)
  have hcap := (div_mul_cancel₀ (V:ℝ) pos.ne').le
  exact carry _ (release_part F valid h hp hH hk hB hcap g hc J)

structure Yield (P J V : ℕ) (μ ν : ℝ) (j w : ℕ) : Prop where
  pos : 0 < ν
  close : |ν-μ| ≤ 1 / P
  copies : (J:ℝ)*ν - (P:ℝ)^2 ≤ j
  length : (1-5/(P:ℝ))*((V:ℝ)/ν) ≤ w

theorem yields (t : Farey) (hp : 10 ≤ P) (hcount : t.count ≤ P^2)
    (pos : 0 < t.total mass) (one : t.total mass ≤ 1)
    (hc : |t.total mass-μ| ≤ 1/P) (hV : P^3 ≤ V) (J : ℕ) :
    Yield P J V μ (t.total mass) (t.take J) (wire P ((V:ℝ)/t.total mass)) := by
  refine ⟨pos,hc,?_,wire_lower hp ?_⟩
  · have hh : (t.count:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hcount
    linarith only [hh,t.take_lower J]
  · have hV' : P ≤ V := (Nat.le_self_pow (by decide : 3 ≠ 0) P).trans hV
    exact (by exact_mod_cast hV' : (P:ℝ) ≤ V).trans (le_div_self (by positivity) pos one)

theorem split_release (F : Type u) [Field F] [Infinite F]
    {A : Tensor F} (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hV : P^3 ≤ V) (hU : P^3 ≤ U) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ))
    (step : ∀ d e, Deg A
      ((piece F false a b V K (low d e (id : Band H 0 → Band H 0))).sum
       (piece F true a c U K (high d e (id : Band H 0 → Band H 0))))) (J : ℕ) :
    ∃ ν ν' : ℝ, ∃ j j' w w' : ℕ, ν+ν'=1 ∧
      Yield P J V μ ν j w ∧ Yield P J U (1-μ) ν' j' w' ∧
      Deg (copies J A)
        ((copies j (block F false a b w (H-4*P) (K+2*P))).sum
         (copies j' (block F true a c w' (H-4*P) (K+2*P)))) := by
  obtain ⟨d,e,l,r,valid,areas,card,tot,err⟩ := Farey.approx hp hl hr
  obtain ⟨vl,vr,he,lo,hi⟩ := valid
  rw [count] at card
  rw [total] at tot
  have err' : |r.total mass-(1-μ)| ≤ 1/P := by
    rw [show r.total mass-(1-μ)=-(l.total mass-μ) by linarith,abs_neg]
    exact err
  have pos : 0 < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hp' : 0 < 1/(P:ℝ) := by positivity
  rw [show 2/(P:ℝ)=2*(1/(P:ℝ)) by ring] at hl hr
  have pl : 0 < l.total mass := by linarith [(abs_le.mp err).1]
  have pr : 0 < r.total mass := by linarith [(abs_le.mp err').1]
  have ol : l.total mass ≤ 1 := by linarith
  have or' : r.total mass ≤ 1 := by linarith
  refine ⟨_,_,_,_,_,_,tot,yields l hp (by omega) pl ol err hV J,
        yields r hp (by omega) pr or' err' hU J,?_⟩
  have full (f : Wedge) : covers (id : Band H 0 → Band H 0) f :=
    fun w _ _ => ⟨w,rfl⟩
  apply (independently_both J (step d e)).trans
  exact (result vl areas.1 hp hH hk hV pl ol _
    (lo.imp (fun f h => covers_lo he h (full f))) J false a b).sum
    (result vr areas.2 hp hH hk hU pr or' _
      (hi.imp (fun f h => covers_hi he h (full f))) J true a c)

/-- Lemma E.1 including the raw division floor. The order of the two
readers of the main polynomial is independent of the auxiliary order. -/
theorem release (F : Type u) [Field F] [Infinite F] (sw : Bool)
    (size : (p+1)*r = b+c+a)
    (hp : 10 ≤ P) (hH : 10*P ≤ H) (hk : P*(H+P^2) ≤ K)
    (hW : P^3 ≤ W/(p+1)) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ)) (J : ℕ) :
    ∃ ν ν' : ℝ, ∃ j j' w w' : ℕ, ν+ν'=1 ∧
      Yield P J ((p+2)*(W/(p+1))) μ ν j w ∧ Yield P J (W/(p+1)) (1-μ) ν' j' w' ∧
      Deg (copies J (block F sw a (b+r) W H K))
        ((copies j (block F sw a b w (H-4*P) (K+2*P))).sum
         (copies j' (block F (!sw) a c w' (H-4*P) (K+2*P)))) := by
  have hV := hW.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < p+2))
  cases sw
  · exact split_release F hp hH hk hV hW hl hr (raw F size W H K) J
  · obtain ⟨x,y,i,j,s,t,tot,hi,hj,h⟩ :=
      split_release F hp hH hk hW hV (μ:=1-μ) (by linarith) (by linarith)
        (raw_rev F size W H K) J
    rw [sub_sub_cancel] at hj
    exact ⟨y,x,j,i,t,s,by linarith,hj,hi,h.trans (Deg.swap_sum ..)⟩

end BorderRank.Steering
