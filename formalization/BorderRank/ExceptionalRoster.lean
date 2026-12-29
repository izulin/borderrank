import BorderRank.ExceptionalSpeed
import BorderRank.ExceptionalAxisControl
import BorderRank.ExceptionalInitial

/-! # From a separated family to the normalized Gaussian calendar -/
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {S : Finset ℕ} {v : ℕ → ℝ} {j : ℕ → ℕ}

/-- The planar packing bound holds at every normalized pair of coordinates. -/
theorem axes_onto (H : Arms) (x : Pt) : ∃ y : Position, atPoint H y = x := by
  let b := (2:ℝ) • Axis.move H x
  let y : Position := ⟨0,gain (z H) b⟩
  have hb : total b = 0 := by unfold b; rw [total_smul,Axis.move_total,mul_zero]
  have h₀ : proj (z H) 0 = 0 := by ext; simp [proj,dot]
  have e : coordinate (z H) y - coordinate (z H) first = b := by
    simp only [coordinate,y,first,h₀,proj_gain _ _ (z_pos H) (z_sum H),hb,zero_smul]
    abel
  refine ⟨y,?_⟩
  rw [atPoint,e]
  change (b 0 / Axis.p H,(b 1-b 2) / Axis.q H) = x
  have hp := Axis.p_pos H
  have hq := Axis.q_pos H
  apply Prod.ext <;> norm_num [b,Axis.move] <;> field_simp; ring

theorem clip_to_gaussian (m x : Pt) (ht : smooth k ≤ t) (hu : t ≤ M k) :
    norming^2*G t m x ≤ 2*(Planar.clip k t (rad m x) + exp (-(poly k^2))) := by
  have h := (smooth_pos _).trans_le ht
  unfold smooth at ht
  rw [Gaussian h,Planar.clip,ite_eq_left ht]
  calc
    _ ≤ 2*Planar.kernel (poly k) t (rad m x) := by
      rw [Planar.kernel,← mul_div_assoc,div_le_div_iff₀ h (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (Planar.extra h hu) (exp_pos (-rad m x/t)).le]
    _ ≤ _ := by linarith only [le_max_right 0 (Planar.kernel (poly k) t (rad m x) - exp (-(poly k^2)))]

theorem clip_dust (f : Large k) (size : (S.card:ℝ) ≤ M k^6) :
    (S.card:ℝ) * exp (-(poly k^2)) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right (size.trans (exp_scale k _)) (exp_pos _).le).trans
  rw [← exp_add,Nat.cast_ofNat]
  exact exp_le_one_iff.mpr (by linarith only [poly_pos k,mul_le_mul_of_nonneg_right f.big (poly_pos k).le])

theorem roster (f : Cloud k a R c U H (1,γ) t S (fun i => (1,v i)) j)
    (imp : Implements f.toWindow) (hs : 1 ≤ S.card) :
    ∃ r : Roster k, r.S = S ∧ ∀ l,
      r.T l = need k H (target (start k a (1,γ)) t) (logs (1,v l) (j l)) ∧
      r.m l = aimAt H (target (start k a (1,γ)) t) (logs (1,v l) (j l)) := by
  let q := target (start k a (1,γ)) t
  let w := fun l => logs (1,v l) (j l)
  let T := fun l => need k H q (w l)
  let m := fun l => aimAt H q (w l)
  have tn : ∀ l ∈ S, poly k^2*radius k^2/4 ≤ T l ∧ T l ≤ poly k^3*radius k^2 :=
    fun l hl => f.toWindow.needs (f.ok l hl).2.2 (f.ok l hl).2.1
  have away : ∀ l ∈ S, smooth k ≤ T l :=
    fun l hl => f.toWindow.time_initial (f.ok l hl).2.2 (f.ok l hl).2.1
  have near : ∀ l ∈ S, (m l).1^2 ≤ 2*T l := by
    intro l hl
    have h : radial (z H) (lag H q (w l) first) ≤ T l :=
      f.toWindow.lag_initial (f.ok l hl).2.2 (f.ok l hl).2.1
    have e := imp.distance q (w l) first
    have h₀ : atPoint H first = 0 := by simp [atPoint,axes]
    change dx true (m l) _ ^2 + dx false (m l) _ ^2 = _ at e
    rw [h₀] at e
    have b : dx true (m l) 0 = -(m l).1 := by simp [dx,X]
    rw [b,neg_sq] at e
    linarith only [e,h,sq_nonneg (dx false (m l) 0)]
  have hc : ∀ i, ∀ x : Pt, floor k +
      ∑ l ∈ S.filter (fun l => smooth k ≤ T l - tick k i),
        norming^2*G (T l-tick k i) (m l) x ≤ poly k^10 := by
    intro i x
    obtain ⟨y,rfl⟩ := axes_onto H x
    let A := S.filter (fun l => smooth k ≤ T l - tick k i)
    have sub : A ⊆ S := filter_subset _ _
    have small : ((A.card):ℝ) ≤ M k^6 :=
      le_trans (by exact_mod_cast card_le_card sub : (A.card:ℝ) ≤ S.card) f.small
    have hsum : ∑ l ∈ A, moment k H q (w l) (tick k i) y ≤ poly k^7 :=
      le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => clip_pos ..))
        (Planar.cap f (tick_pos k i) y)
    have hc : ∑ l ∈ A, norming^2*G (T l-tick k i) (m l) (atPoint H y) ≤
        ∑ l ∈ A, 2*(moment k H q (w l) (tick k i) y + exp (-(poly k^2))) := by
      apply sum_le_sum
      intro l hl
      have e : rad (m l) (atPoint H y) = radial (z H) (lag H q (w l) y) := by
        unfold rad m
        rw [imp.distance]
        ring
      have h := clip_to_gaussian (m l) (atPoint H y) (mem_filter.mp hl).2
        ((sub_le_self _ (tick_pos k i)).trans ((tn l (sub hl)).2.trans (all_time f.room.toLarge)))
      rw [e] at h
      exact h
    conv_rhs at hc => rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    have le : 10*poly k^7 ≤ poly k^10 := pmul f.room.big (by norm_num) (by decide)
    change floor k + ∑ l ∈ A, norming^2*G (T l-tick k i) (m l) (atPoint H y) ≤ _
    linarith only [floor_small k,hc,hsum,clip_dust f.room.toLarge small,le,
      one_le_pow₀ (poly_ge k) (n:=7)]
  exact ⟨⟨f.room.toLarge,S,T,m,S.card,rfl,hs,f.small,fun l h => (tn l h).2,fun l h => (tn l h).1,
      away,fun l _ => imp.axis (v l) (j l),near,hc⟩,rfl,fun l => ⟨rfl,rfl⟩⟩

end BorderRank.Exceptional.Line
