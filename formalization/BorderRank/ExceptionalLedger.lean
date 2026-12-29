import BorderRank.ExceptionalBalance

/-! # Entropy telescopes when centers are deleted

A phase advances each current target before deleting misses. The entropy
density is decreasing in the mass throughout the capped range. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real MeasureTheory Filter Finset Stop Gauss
variable {k i j : ℕ} {s t x y C : ℝ}

theorem ent_order (hx : 0 < x) (hy : x ≤ y) (hc : exp 1*y ≤ C) :
    y*log (y/C) ≤ x*log (x/C) := by
  have p := hx.trans_le hy
  have q := (mul_pos (exp_pos _) p).trans_le hc
  have e := entropy_line hx p q
  have l : 1+log (y/C) ≤ 0 := by
    rw [log_div p.ne' q.ne']
    have d := log_le_log (mul_pos (exp_pos _) p) hc
    rw [log_mul (exp_pos _).ne' p.ne',log_exp] at d
    linarith only [d]
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) l]

theorem H_nested {f g : Fn} (hs : 0 < s) (ht : 0 < t) (p : Pt)
    (hf : Nice f) (hg : Nice g) (e : ∀ x, f x ≤ H t x g) :
    H s p f ≤ H (s+t) p g := by
  obtain ⟨B,hb⟩ := hg.2
  have i : Integrable (fun z : Pt × Pt => G s p z.1 * G t z.1 z.2 * g z.2) :=
    (weight_int hs ht p).mul_bdd (hg.1.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => show ‖g z.2‖ ≤ B by rw [norm_eq_abs];exact hb _)
  have h := i.integral_prod_left
  simp only [mul_assoc,integral_const_mul] at h
  rw [← H_H hs ht p hg]
  exact integral_mono (hf.int hs p) h
    (fun x => mul_le_mul_of_nonneg_left (e x) (G_pos hs p x).le)

namespace Roster
variable (r : Roster k)

def full (i : ℕ) : Mix ℕ where
  S := (r.board i).S
  τ l := (r.board i).τ l-span k
  m := r.m
  e := floor k
  B := norming^2
  pos := floor_pos _
  large := sq_pos_of_pos norming_pos
  time _ h := sub_pos.mpr ((sub_pos.mp (smudge r.toLarge)).trans_le ((r.active i).time _ h))
  axis l h := r.axis l (r.list _ h)

theorem full_raw (i : ℕ) : (r.full i).raw (span k+0) = (r.board i).raw 0 := by
  funext x
  simp only [full,Mix.raw,add_zero,zero_add,add_sub_cancel]
  rfl

theorem full_fish (i : ℕ) (b : Bool) :
    (r.full i).fish (span k+0) b = (r.board i).fish 0 b := by
  funext x
  rw [Mix.fish,Mix.fish,J,J,r.full_raw i]
  simp only [full,Mix.slope,add_zero,zero_add,add_sub_cancel]
  rfl

theorem full_bound (i : ℕ) (x : Pt) :
    (r.full i).raw 0 x ≤ 2*poly k^10 := by
  have e (l) (hl : l ∈ (r.board i).S) :
      norming^2*G (0+((r.board i).τ l-span k)) (r.m l) x ≤
        2*(norming^2*G (0+(r.board i).τ l) (r.m l) x) := by
    have hp := (r.board i).time _ hl
    have hq : 0 < (r.board i).τ l-span k := (r.full i).time l hl
    have sub : (r.board i).τ l-span k ≤ (r.board i).τ l :=
      sub_le_self _ (span_pos _).le
    have he := exp_le_exp.mpr (show -rad (r.m l) x/((r.board i).τ l-span k) ≤
        -rad (r.m l) x/(r.board i).τ l by
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (rad_nonneg _ _) hq sub)
    rw [zero_add,zero_add,Gaussian hq,Gaussian hp]
    have q : (r.board i).τ l ≤ 2*((r.board i).τ l-span k) := by
      linarith only [factor r.toLarge,(r.active i).time _ hl,span_pos k]
    rw [← mul_div_assoc,div_le_div_iff₀ hq hp]
    linarith only [mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_left q (exp_pos (-rad (r.m l) x/(r.board i).τ l)).le]
  have h := sum_le_sum e
  rw [← mul_sum _ _ (2:ℝ)] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (r.bound i x) (by norm_num : (0:ℝ) ≤ 2))
  unfold Mix.raw
  rw [mul_add]
  exact add_le_add (show floor k ≤ 2*floor k by linarith only [floor_pos k]) h

theorem delete (i : ℕ) (x : Pt) :
    (r.board (i+1)).raw 0 x ≤ (r.full i).raw 0 x := by
  have e : (r.board (i+1)).raw 0 x = floor k + ∑ l ∈ (r.board (i+1)).S,
      norming^2*G (0+((r.board i).τ l-span k)) (r.m l) x := by
    unfold Mix.raw
    simp_rw [r.shift_one]
    rfl
  rw [e]
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (r.nested (Nat.le_succ i)) fun l hl _ =>
    (mul_pos (sq_pos_of_pos norming_pos) (G_pos ((r.full i).posT le_rfl hl) ..)).le

def entropyCap (k : ℕ) := 2*exp 1*poly k^10
theorem entropyCap_pos (k : ℕ) : 0 < entropyCap k :=
  mul_pos (by positivity) (pow_pos (poly_pos k) _)

def ep (i : ℕ) : Fn := ent (entropyCap k) ((r.board i).raw 0)
def toll (i : ℕ) : Fn := fun x => r.ep i x + span k/2*
  ((r.board i).fish 0 true x + (r.board i).fish 0 false x)

theorem ep_nice (i : ℕ) : Nice (r.ep i) :=
  ((r.board i).nice le_rfl).ent (r.board i).pos ((r.board i).floor le_rfl) (entropyCap_pos _)

theorem toll_step (i : ℕ) (p : Pt) : r.toll i p ≤ H (span k) p (r.ep (i+1)) := by
  have b := (r.full i).reversible (span_pos k) le_rfl p (entropyCap_pos k)
  rw [r.full_raw,r.full_fish,r.full_fish] at b
  apply b.trans
  apply H_mono (span_pos k) p (((r.full i).nice le_rfl).ent (r.full i).pos
    ((r.full i).floor le_rfl) (entropyCap_pos k)) (r.ep_nice _)
  intro x
  apply ent_order ((r.board (i+1)).positive le_rfl x) (r.delete i x)
  exact (mul_le_mul_of_nonneg_left (r.full_bound i x) (exp_pos _).le).trans_eq
    (by unfold entropyCap;ring)

theorem toll_total (p : Pt) :
    (∑ j ∈ Ico 0 (rounds k), span k*H (delay k 0 j) p ((r.board j).fish 0 true)) +
    (∑ j ∈ Ico 0 (rounds k), span k*H (delay k 0 j) p ((r.board j).fish 0 false)) ≤
      2*r.total 0 p*log (entropyCap k/r.total 0 p) := by
  let F j := H (delay k 0 j) p (r.ep j)
  have e (j) (_ : j ∈ Ico 0 (rounds k)) :
      span k*H (delay k 0 j) p ((r.board j).fish 0 true) +
      span k*H (delay k 0 j) p ((r.board j).fish 0 false) ≤ 2*(F (j+1)-F j) := by
    have ht := delay_pos (Nat.zero_le j) k
    have h₁ := ((r.board j).niceJ le_rfl true).plus ((r.board j).niceJ le_rfl false)
    have h₂ := (Nice.const (span k/2)).times h₁
    have e := H_nested ht (span_pos k) p ((r.ep_nice j).plus h₂) (r.ep_nice _)
      (r.toll_step j)
    rw [H_add ht p (r.ep_nice j) h₂,H_smul,H_add ht p ((r.board j).niceJ le_rfl true)
      ((r.board j).niceJ le_rfl false),← delay_add] at e
    unfold F
    linarith only [e]
  have last : F (rounds k) ≤ 0 := by
    have ht := delay_pos (Nat.zero_le (rounds k)) k
    have le : ∀ x, r.ep (rounds k) x ≤ 0 := by
      intro x
      apply mul_nonpos_of_nonneg_of_nonpos ((r.board _).positive le_rfl x).le
      apply log_nonpos (div_pos ((r.board _).positive le_rfl x) (entropyCap_pos k)).le
      rw [div_le_one (entropyCap_pos k)]
      apply (r.bound _ _).trans
      exact le_mul_of_one_le_left (pow_pos (poly_pos k) _).le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr zero_le_one))
    exact (H_mono ht p (r.ep_nice _) (Nice.const _) le).trans_eq (H_const ht p 0)
  have first : -r.total 0 p*log (entropyCap k/r.total 0 p) ≤ F 0 := by
    have b := (r.board 0).reversible (smooth_pos k) le_rfl p (entropyCap_pos k)
    rw [add_zero] at b
    unfold F ep
    rw [delay_self,neg_mul,← mul_neg,← log_inv,inv_div]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by have := smooth_pos k; positivity)
      (add_nonneg ((r.board 0).J_nonneg (smooth_pos k).le true p)
        ((r.board 0).J_nonneg (smooth_pos k).le false p)))) b
  rw [← sum_add_distrib]
  apply (sum_le_sum e).trans
  rw [← mul_sum,sum_Ico_sub _ (Nat.zero_le _)]
  linarith only [last,first]

end Roster
end BorderRank.Exceptional.Line
