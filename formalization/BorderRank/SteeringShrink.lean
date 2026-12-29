import BorderRank.SteeringResize
import BorderRank.SteeringSmall

/-!
Reducing auxiliary dimensions. The chosen integer interval starts at
N = floor(((E+4)K+H)/(AE))+1 and supports all good Farey sectors.
The final reader-interval map returns exactly m channels.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Resize
open ThinMatmul.Border
universe u

variable {A m D K H J M N P V E T : ℕ}

structure Bounds (A m E D P T H K M N V : ℕ) : Prop where
  pos : 0 < A
  rate : 10 ≤ E
  den : 0 < D
  scale : E ≤ P
  minDen : A*E*D ≤ T
  top : 2*P ≤ H
  space : E*(H+P^2) ≤ K
  width : E*P^2 ≤ V
  height : E*(A*M) ≤ (E+1)*H
  length : E*(A*m*N) ≤ (E+1)*K
  room : A*E*m*M ≤ K
  slack : A*E+(E+4)*(2*P) ≤ H
  rounding : D*((E+4)*(2*P))+K+2*P ≤ D*H

def start (A E K H : ℕ) := ((E+4)*K+H)/(A*E)+1

namespace Bounds

variable (h : Bounds A m E D P T H K M N V)
include h

theorem full : 0 < A*E := Nat.mul_pos h.pos (lt_of_lt_of_le (by decide) h.rate)

theorem start_lo : (E+4)*K+H ≤ A*E*start A E K H :=
  (Nat.lt_mul_div_succ _ h.full).le

omit h in
theorem start_hi : A*E*start A E K H ≤ (E+4)*K+H+A*E := by
  rw [start,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem reader : m*N+(m-1)*M ≤ start A E K H := by
  apply Nat.le_of_mul_le_mul_left _ h.full
  have hm := Nat.mul_le_mul_left (A*E)
    (Nat.mul_le_mul_right M (show m-1 ≤ m by omega))
  nlinarith only [hm,h.room,h.length,h.start_lo,Nat.zero_le K,Nat.zero_le H]

theorem fits_both (f : Wedge) (hd : f.d ≤ P) (he : f.e ≤ P)
    (ok : T ≤ min f.d f.e) :
    f.fits (H-(f.d+f.e)) K M (start A E K H)
      (dilation (A*E) (E+4) f.d) (dilation (A*E) (E+4) f.e) := by
  obtain ⟨hd',he'⟩ := le_min_iff.mp (h.minDen.trans ok)
  apply fit f h.full h.den hd' he'
  · have hlo := Nat.mul_le_mul_left D h.start_lo
    have hl : K+f.d+f.e ≤ K+2*P := by omega
    apply (Nat.mul_le_mul_left _ hl).trans
    nlinarith only [hlo,h.rounding]
  · have hsum := h.top
    have hu := Nat.mul_le_mul_left (E+4) (show f.d+f.e ≤ 2*P by omega)
    have hs := congrArg ((E+4) * ·) (Nat.add_sub_of_le
      (show f.d+f.e ≤ H by omega))
    nlinarith only [start_hi (A:=A) (E:=E) (K:=K) (H:=H),h.height,h.slack,hu,hs,Nat.zero_le H]

def earned (A E T J : ℕ) (f : Wedge) :=
  if min f.d f.e < T then 0 else J/(dilation (A*E) (E+4) f.d * dilation (A*E) (E+4) f.e)

theorem task (F : Type u) [Field F] [Infinite F] (J : ℕ) (f : Wedge)
    (hf : P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P) :
    Farey.task H K J (fun f => f.allocation V) (earned A E T J)
      (wired (wire E V) (aux F M (start A E K H))) f := by
  intro S _ g hc
  unfold earned
  split
  · exact no_copies ..
  · rename_i hn
    have hQ : f.d*f.e ≤ P^2 := by rw [pow_two]; exact Nat.mul_le_mul hf.2.1 hf.2.2
    have hk := (Nat.mul_le_mul_left E (Nat.add_le_add_left hQ H)).trans h.space
    have hv : (E:ℝ)*(f.d*f.e:ℝ) ≤ V := by
      exact_mod_cast (Nat.mul_le_mul_left E hQ).trans h.width
    have ht := h.top
    have hd := hf.2.1
    have he := hf.2.2
    exact f.leaf F h.rate (h.scale.trans hf.1) hk hv (by omega) (positive ..)
      (positive ..) (h.fits_both f hd he (by omega)) g hc J

theorem count (f : Wedge) (J : ℕ) :
    ((J:ℝ)*A^2*(1-10/(E:ℝ))) *
        (Farey.mass f - (if min f.d f.e < T then Farey.mass f else 0)) ≤
      (earned A E T J f:ℝ) + 1 := by
  unfold earned
  split
  · simp
  · rename_i hf
    have hu := (Nat.le_mul_of_pos_right (A*E) h.den).trans
      (h.minDen.trans (le_of_not_gt hf))
    rw [sub_zero]
    exact retention f h.rate (le_min_iff.mp hu).1 (le_min_iff.mp hu).2 J

omit h in
theorem total_sub (t : Farey) (f g : Wedge → ℝ) :
    t.total (fun s => f s-g s) = t.total f-t.total g := by
  induction t with
  | leaf _ => rfl
  | split a b l r il ir => rw [Farey.total,Farey.total,Farey.total,il,ir]; ring

theorem harvest (F : Type u) [Field F] [Infinite F] (J : ℕ) {t : Farey}
    (valid : t.Valid) (good : t.All (fun f => P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P))
    (size : t.count ≤ P^2) (whole : t.total Farey.mass = 1)
    (loss : t.total (fun f => if min f.d f.e < T then Farey.mass f else 0) ≤ 4/(E:ℝ)) :
    ∃ j w : ℕ, (J:ℝ)*A^2*(1-14/(E:ℝ))-(P:ℝ)^2 ≤ j ∧
      (1-5/(E:ℝ))*V*m ≤ w ∧
      Deg (copies J (wired V (aux F H K))) (copies j (wired w (aux F M N))) := by
  have counts := Farey.yield (c:=earned A E T J)
    (w:=fun f => Farey.mass f - (if min f.d f.e < T then Farey.mass f else 0))
    (B:=(J:ℝ)*A^2*(1-10/(E:ℝ))) (Farey.All.full t (fun f => h.count f J))
  rw [total_sub,whole] at counts
  have fit := Farey.budget (B:=(V:ℝ)) (v:=fun f => f.allocation V)
    (Farey.All.full t (fun f => f.allocation_le (Nat.cast_nonneg _)))
  rw [whole,mul_one] at fit
  refine ⟨t.add (earned A E T J), wire E V*m, ?_, ?_, ?_⟩
  · have hE : (10:ℝ) ≤ E := by exact_mod_cast h.rate
    have hs : (t.count:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast size
    let b := t.total (fun f => if min f.d f.e < T then Farey.mass f else 0)
    have hδ : 0 ≤ 10/(E:ℝ) := by positivity
    have hu : 10/(E:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hE
    have hb : b ≤ 4/(E:ℝ) := loss
    have lo : 1-14/(E:ℝ) ≤ (1-10/(E:ℝ))*(1-b) := by
      have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)
      have h₂ := mul_nonneg hδ (show 0 ≤ 4/(E:ℝ) by positivity)
      rw [show 14/(E:ℝ)=10/E+4/E by ring]
      linarith
    have hq := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (J:ℝ)*A^2)
    unfold b at hq
    linarith only [hs,hq,counts]
  · have hp : 0 < P := (lt_of_lt_of_le (by decide) h.rate).trans_le h.scale
    have hV := (Nat.le_mul_of_pos_right E (by positivity : 0 < P^2)).trans h.width
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (wire_lower h.rate (by exact_mod_cast hV)) (by positivity)
  · have start' := Farey.batch valid (good.imp (fun f => h.task F J f)) (id : Band H 0 → Band H 0)
      (Farey.All.full t (fun _ w _ _ => ⟨w,rfl⟩))
    apply (independently J (wire_le _ (Nat.cast_le (α:=ℝ) |>.mp fit))).trans
    apply start'.trans
    apply independently
    apply ((Deg.refl _).prod (shrink_interval F h.reader)).trans
    apply ((Deg.refl _).prod (Deg.swap ..)).trans
    apply (Deg.unassoc ..).trans
    exact (wire_prod F le_rfl).keep _

end Bounds
end BorderRank.Steering.Resize
