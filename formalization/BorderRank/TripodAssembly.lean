import BorderRank.TripodStages
import BorderRank.TripodLabels

/-!
# The two compression estimates and the finite-size conversion theorem

The shift construction uses the external placement rules and the strict
rectangular exponent upper bound. Copy-index compression uses Li's
inequality. We work on coordinate tensors over an infinite field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Tripod
open Real Filter Finset
universe u
variable {K : Type u} [Field K] {h : Arms}
variable {X V : Tensor K} {r L : ℕ}

namespace Cycle

theorem projected_center (s : Contact K h) (fx : 0 < s.f X) (fv : 0 < s.f V)
    (conv : Conv r X 1 V) (lo : (r:ℝ) ≤ 2^L) :
    logb 2 (center h V) ≤ L + logb 2 (s.f X) + 2*s.gap V := by
  have vpos := fv.trans_le (s.bound V)
  have vc : s.f V ≤ (2:ℝ)^L*s.f X :=
    (show s.f V ≤ (r:ℝ)*s.f X by simpa using s.price conv).trans
      (mul_le_mul_of_nonneg_right lo fx.le)
  have vb := (Real.logb_le_logb (show (1:ℝ)<2 by norm_num) fv (fv.trans_le vc)).mpr vc
  have h2 : logb 2 2 = 1 := by simpa only [bits_one] using logb_bits 1
  rw [logb_mul (by positivity) fx.ne',logb_pow,h2,mul_one] at vb
  have ln : 1/2 ≤ log 2 := by
    have h0 := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [log_inv] at h0
    linarith
  have ratio : logb 2 (center h V / s.f V) ≤ 2*s.gap V := by
    unfold logb
    apply (div_le_iff₀ (by linarith : 0 < log 2)).mpr
    have lo' := mul_le_mul_of_nonneg_left ln (show 0 ≤ s.gap V by linarith [s.gap_ge fv])
    unfold Contact.gap at *
    linarith only [lo']
  rw [logb_div vpos.ne' fv.ne'] at ratio
  linarith only [ratio,vb]

theorem slot_budget (s : Contact K h) (z : Placement s) (fx : 0 < s.f X) (fv : 0 < s.f V)
    (conv : Conv r X 1 V) (lo : (r:ℝ) ≤ 2^L)
    (f : Maps K (batch (2^L) X).shape V.shape) :
    Budget z (single (L:=L) X f) (fun _ => 1) (fun _ => room h (s.gap V) 0)
      (L + logb 2 (s.f X) + 1) := by
  intro x hx
  have hd := s.gap_ge fv
  have hp : 0 < s.gap V := by linarith
  have hl := (le_div_iff₀ hp).mp (room_zero h hd)
  have cap : room h (s.gap V) 0 ≤ 0.0001 := by
    have b := room_zero h hd
    exact b.trans ((div_le_iff₀ hp).mpr (by linarith))
  have inside : Inside x := fun i => ⟨by linarith [(hx i).1],(hx i).2⟩
  apply (z.slot X V f x fx inside).trans
  have gap := mul_le_mul_of_nonneg_right (hx ()).1 hp.le
  have vc := mul_le_mul_of_nonneg_left (projected_center s fx fv conv lo)
    (sub_nonneg.mpr (hx ()).2)
  linarith only [gap,vc,hl]

theorem many_aux (s : Contact K h) (hw : Exponent K) {D : ℝ} (hd : 1 ≤ D) (k : ℕ) :
    ∃ (m J : ℕ), 10000 ≤ (m:ℝ) ∧ (J:ℝ) = bits (m/2) ∧ (J:ℝ)^2 ≤ bits m ∧
      ∀ j < k, Nonempty (Aux s m (lengthAt h.sigma D j)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (aux_eventually s hw hd k)
  let p := n+10000
  have jb : ((2^p:ℕ):ℝ) = bits (((2*p:ℕ):ℝ)/2) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(p:ℝ)/2=p by ring,bits,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨2*p,2^p,?_,jb,?_,hn _ (by unfold p; omega)⟩
  · exact_mod_cast (by unfold p; omega : 10000 ≤ 2*p)
  · rw [jb,pow_two,← bits_add]
    apply bits_mono
    linarith

end Cycle

/-- Construction of the entire run from the ordinary exponent estimate
and the pricing rules on placed arrays. -/
theorem shiftRuns (s : Contact K h) (hw : Exponent K) (atg : Cycle.Placement s)
    (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) : s.system.ShiftRuns h := by
  intro r X V _ fx fv conv L k lo _ fits
  change 0 < s.f X at fx
  change 0 < s.f V at fv
  change Conv r X 1 V at conv
  change (∑ j ∈ range k, lengthAt h.sigma (s.gap V) j) ≤ L at fits
  have hd := s.gap_ge fv
  obtain ⟨m,J,hm,hj,j2,aux⟩ := Cycle.many_aux s hw hd k
  have mp : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have dc : batch (2^L) X ⊵ V :=
    ((unitTensor.mono K (show r ≤ 2^L by exact_mod_cast lo)).right X).trans
      ((show batch r X ⊵ batch 1 V from conv).trans (Deg.one V))
  obtain ⟨f,hf⟩ := s.approx dc (show s.f V / 2 < s.f V by linarith)
  let W := Cycle.single (L:=L) X f
  have approx : s.f V/2 < s.f (Cycle.close W) := by
    unfold W
    rw [Cycle.close_single]
    exact hf
  refine ⟨Cycle.close W,m,J,approx.le,hm,j2,?_⟩
  let B := L + logb 2 (s.f X) + 1
  have lvl := Cycle.levels atg B mp hu hv hj hd 0 k
    (by simpa only [Nat.zero_add] using aux) Unit L (by simpa using fits)
  have cap : room h (s.gap V) 0 ≤ 0.0001 := by
    exact (room_zero h hd).trans ((div_le_iff₀ (show 0 < s.gap V by linarith)).mpr
      (by linarith))
  have safe : Cycle.Safe (room h (s.gap V) 0) (fun _ : Unit => (1:ℝ)) :=
    ⟨fun _ => by linarith,fun _ => le_rfl⟩
  have r0 := lvl W _ B (by linarith) safe (Cycle.slot_budget s atg fx fv conv lo f)
  simp only [Fintype.card_unit,Nat.cast_one,one_mul,sub_self,sub_zero] at r0
  exact r0

theorem escape (s : Contact K h) (hw : Exponent K) (atg : Cycle.Placement s)
    (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    s.system.Escape h.A h.t exponent escapeFactor :=
  s.system.escape h hu hv (shiftRuns s hw atg hu hv)

/-- Both parts of Theorem 2.1 in a common coordinate system. -/
theorem compression [Infinite K] (s : Contact K h) (hw : Exponent K)
    (atg : Cycle.Placement s) (li : ∀ i, s.Li i)
    (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    s.system.Escape h.A h.t exponent escapeFactor ∧ s.system.Labels h.A labelFactor :=
  ⟨escape s hw atg hu hv,labels s li⟩

end BorderRank.Tripod
