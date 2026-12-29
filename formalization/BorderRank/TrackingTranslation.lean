import BorderRank.TrackingAssembly

/-! The total weight on a fine integer grid follows by applying the
packet bound to each residue class of a sufficiently large spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Tripod Tripod.Sharing Finset
open scoped Classical
universe u

theorem grouped (T : Finset ℤ) (w : ℤ → ℝ) {x C : ℝ} (hx : 1 ≤ x) (pc : 0 ≤ C)
    (h : ∀ {n : ℕ} (t : Fin n → ℤ), (∀ i, t i ∈ T) →
      (∀ i j, i.val=j.val+1 → x ≤ (t i:ℝ)-t j) → (∑ i, w (t i)) ≤ C) :
    ∑ t ∈ T, w t ≤ 2*x*C := by
  let m := ⌈x⌉
  have pm : 0 < m := Int.ceil_pos.mpr (by linarith)
  have t : ∀ i ∈ T, i%m ∈ Ico 0 m := fun i _ => mem_Ico.mpr
    ⟨Int.emod_nonneg i pm.ne',Int.emod_lt_of_pos i pm⟩
  rw [← sum_fiberwise_of_maps_to t w]
  apply le_trans (b:=∑ _ ∈ Ico 0 m, C)
  · refine sum_le_sum (fun j _ => ?_)
    let U := T.filter (fun i => i%m=j)
    let f : Fin U.card ↪o ℤ := U.orderEmbOfFin rfl
    have hU (i : Fin U.card) : f i ∈ T ∧ f i%m=j := mem_filter.mp (U.orderEmbOfFin_mem rfl i)
    have eq : (∑ i, w (f i)) = ∑ i ∈ U, w i := by
      rw [← sum_image (f:=w) (g:=f) f.injective.injOn]
      rw [show univ.image f = U from U.image_orderEmbOfFin_univ rfl]
    apply le_trans eq.ge
    apply h _ (fun i => (hU i).1)
    intro a b e
    have hf : f b < f a := f.strictMono (by omega)
    have hd : m ∣ f a-f b := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ((hU a).2.trans (hU b).2.symm))
    exact (Int.le_ceil x).trans (by exact_mod_cast Int.le_of_dvd (sub_pos.mpr hf) hd)
  rw [sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero]
  apply mul_le_mul_of_nonneg_right _ pc
  rw [show (m.toNat:ℝ)=(m:ℝ) by exact_mod_cast Int.toNat_of_nonneg pm.le];unfold m
  linarith only [hx,Int.ceil_lt_add_one x]

namespace Region
variable {F : Type u} [Field F] {α Q : ℝ} {M d J B : ℕ} {b : ℕ → ℕ}
    (w : Region F α M d J b)

theorem above_one (B : ℕ) (p : Block α M) : 1 ≤ step α M B := by
  have h := labelFactor_pos
  have l : 0 < log 16 := log_pos (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (by unfold spacing;linarith)
    (by linarith [p.wide,sqrt_nonneg (log B)])

theorem spaced {t u : ℤ} (pt : t ∈ w.band) (pu : u ∈ w.band)
    (pb : 1 ≤ B) (gap : step α M B ≤ (t:ℝ)-u) :
    let h := widthArms (w.a.block.arms w.lo)
    log (w.outWidth u:ℝ) ≤ log (w.outWidth t:ℝ) ∧
    log 16 + labelFactor*(1+h.A*√(log (↑(span α M*B):ℝ))) ≤
      (1-(h.Y+h.Z))*min h.Y h.Z*(log (w.outWidth t:ℝ)-log (w.outWidth u:ℝ)) := by
  have l : w.shifted t 0 - allowance w.a.k ≤ log (w.outWidth t) :=
    (grid_log (w.wire_value pt).1).1
  have h : log (w.outWidth u) ≤ w.shifted u 0 - allowance w.a.k+1 :=
    (grid_log (w.wire_value pu).1).2
  have e : step α M B-1 ≤ log (w.outWidth t)-log (w.outWidth u) := by
    simp only [shifted,Pi.add_apply,Pi.smul_apply,Move.unit,ite_true,smul_eq_mul,mul_one] at l h
    linarith only [l,h,gap]
  have p := w.a.block
  have v := p.arms w.lo
  have q := p.at_most_one w.lo w.hi
  obtain ⟨lo,hi⟩ := p.reciprocal w.lo w.hi
  have a := (p.adjacent v q lo hi).1
  have z := sub_nonneg.mpr (above_one B p)
  have pk := p.spread_pos
  exact ⟨sub_nonneg.mp (z.trans e),(p.step_price pb v q lo hi).trans
    (mul_le_mul a e z ((by positivity : 0 ≤ 1/(16*spread α M)).trans a))⟩

end Region
end BorderRank.Tracking
