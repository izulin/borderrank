import BorderRank.ExceptionalTraceFree

/-! # Reverse local logarithmic Sobolev inequality for the active list -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {p : Pt}

theorem entropy_line {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < C) :
    x*log (y/C)+x-y ≤ x*log (x/C) := by
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at e
  rw [log_div hy.ne' hc.ne',log_div hx.ne' hc.ne']
  linarith only [e]

theorem G_log (hs : 0 < s) (m x : Pt) :
    log (G s m x) = -(dx true m x^2+dx false m x^2)/(2*s) -
      2*log (√s*norming) := by
  have p := norming_pos
  rw [G,log_mul (bell_pos hs ..).ne' (bell_pos hs ..).ne']
  unfold bell base
  rw [log_div (exp_pos _).ne' (by positivity),log_div (exp_pos _).ne' (by positivity),
    log_exp,log_exp]
  simp only [dx,X,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem tilted (hs : 0 < s) (m v x : Pt) :
    log (G s (m+s • v) x) - log (G s m x) =
      v.1*dx true m x + v.2*dx false m x - s/2*(v.1^2+v.2^2) := by
  rw [G_log hs,G_log hs]
  simp only [dx,X,ite_true,Bool.false_eq_true,ite_false,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  ring

theorem divergence (hs : 0 < s) (m v x : Pt) {z w C : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hc : 0 < C) :
    G s m x*( (log (w/C)+1-s/2*(v.1^2+v.2^2))*z +
       v.1*(dx true m x*z) + v.2*(dx false m x*z)) - w*G s (m+s • v) x ≤
      G s m x*(z*log (z/C)) := by
  have a := G_pos hs (m+s • v) x
  have b := G_pos hs m x
  have d := entropy_line hz (div_pos (mul_pos hw a) b) hc
  rw [log_div (div_pos (mul_pos hw a) b).ne' hc.ne',log_div (mul_pos hw a).ne' b.ne',
    log_mul hw.ne' a.ne'] at d
  rw [log_div hw.ne' hc.ne']
  have e := mul_le_mul_of_nonneg_left d b.le
  rw [mul_sub (G s m x),mul_div_cancel₀ _ b.ne'] at e
  linarith only [e,congrArg (fun q => G s m x*z*q) (tilted hs m v x)]

namespace Mix
variable (u : Mix I)

theorem tally (hs : 0 < s) (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    H s p (fun x => dx b p x * u.raw t x) = s * u.slope (s+t) b p := by
  let w (i : I) (x : Pt) := u.B*(dx b p x*G (t+u.τ i) (u.m i) x)
  have e (x : Pt) : G s p x*(dx b p x*u.raw t x) =
      u.e*(dx b p x*G s p x) + ∑ i ∈ u.S, G s p x*w i x := by
    rw [raw,mul_add,mul_add,mul_sum,mul_sum]
    congr 1
    · ring
    apply sum_congr rfl
    intro i _
    unfold w;ring
  have hi (i : I) (h : i ∈ u.S) :
      Integrable (fun x => G s p x*w i x) := by
    have a := (Nice.gauss (u.posT ht h) (u.m i)).byInt (dx1_int b hs p)
    convert a.const_mul u.B using 1
    ext x
    unfold w;ring
  unfold H
  simp_rw [e]
  rw [integral_add ((dx1_int b hs p).const_mul _) (integrable_finsetSum u.S hi),
    integral_const_mul,dx_mean b hs,mul_zero,zero_add,integral_finsetSum u.S hi,slope,mul_sum]
  apply sum_congr rfl
  intro i h
  change H s p (w i) = _
  unfold w
  rw [H_smul,H_dx b hs (u.posT ht h),add_assoc]
  ring

theorem tally_int (hs : 0 < s) (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    Integrable (fun x => G s p x * (dx b p x * u.raw t x)) := by
  simp_rw [mul_left_comm (G s p _) (dx b p _),← mul_assoc]
  exact (u.nice ht).byInt (dx1_int b hs p)

theorem reversible (hs : 0 < s) (ht : 0 ≤ t) (p : Pt) {C : ℝ} (hc : 0 < C) :
    ent C (u.raw (s+t)) p + s/2*(u.fish (s+t) true p + u.fish (s+t) false p) ≤
      H s p (ent C (u.raw t)) := by
  let v : Pt := (u.speed (s+t) true p,u.speed (s+t) false p)
  let w := u.raw (s+t) p
  let A := log (w/C)+1-s/2*(v.1^2+v.2^2)
  have h₁ := ((u.nice ht).int hs p).const_mul A
  have h₂ := (u.tally_int hs ht true p).const_mul v.1
  have h₃ := (u.tally_int hs ht false p).const_mul v.2
  have h₄ := (G_int hs (p+s • v)).const_mul w
  have h₅ := ((u.nice ht).ent u.pos (u.floor ht) hc).int hs p
  have hst := add_nonneg hs.le ht
  have hw : 0 < w := u.positive hst p
  have e := integral_mono (((h₁.add h₂).add h₃).sub h₄) h₅ (by
    intro x
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold ent A
    linarith only [divergence hs p v x (u.positive ht x) hw hc])
  have hq := integral_sub ((h₁.add h₂).add h₃) h₄
  have hr := integral_add (h₁.add h₂) h₃
  have ha := integral_add h₁ h₂
  simp only [Pi.sub_apply,Pi.add_apply] at e hq hr ha
  rw [hq,hr,ha,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,G_one hs] at e
  have b := u.smooth hs ht p
  have d := u.tally hs ht true p
  have d' := u.tally hs ht false p
  unfold H at b d d' ⊢
  rw [b,d,d'] at e
  rw [u.J_eq hst,u.J_eq hst]
  have aux (i : Bool) : u.slope (s+t) i p = u.speed (s+t) i p*w :=
    (div_mul_cancel₀ _ hw.ne').symm
  rw [aux,aux] at e
  unfold A v w at e
  change u.raw (s+t) p * log (u.raw (s+t) p / C) + _ ≤ _
  linarith only [e]

end Mix
end BorderRank.Exceptional.Gauss
