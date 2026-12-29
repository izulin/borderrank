import BorderRank.FlowCalendar
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat
namespace Calendar
variable (l : Calendar) {i n u : ℕ} {t r : ℝ}

def remove (i : ℕ) : Calendar :=
  { l with
    I := l.I.erase i
    pos := fun _ hi => l.pos _ (mem_of_mem_erase hi)
    budget := le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun i hi _ => l.pos i hi)) l.budget }

theorem rm (hi : i ∈ l.I) (j : ℕ) (t r : ℝ) :
    (l.remove i).M t r j + l.fee i*Heat.G (l.T t i) r*((l.T t i)⁻¹)^j = l.M t r j :=
  sum_erase_add _ _ hi

theorem Fremove (i u) : ((l.remove i).F u).I = (l.F u).I.erase i := by
  unfold F
  ext j
  rw [mem_filter,mem_erase,mem_filter]
  change (j ∈ l.I.erase i ∧ l.b ≤ l.T u j) ↔ _
  rw [mem_erase,and_assoc]

theorem extra (hi : i ∈ (l.F u).I) (j : ℕ) (r : ℝ) :
    (l.F u).M j r =
      ((l.remove i).F u).M j r+(l.F u).mass r i*(l.F u).x i^j := by
  unfold Family.M
  rw [Fremove]
  exact (sum_erase_add _ _ hi).symm

theorem extra_bound (hi : i ∈ l.I) (early : ∀ j ∈ l.I, l.due i ≤ l.due j)
    (ht : t ≤ u) (hr : 0 ≤ r) :
    |(l.F u).solution l.terms 0 (u-t) r-((l.remove i).F u).solution l.terms 0 (u-t) r| ≤
      if i ∈ (l.F u).I then 2*l.fee i*Heat.G (l.T t i) r*((l.T t i)⁻¹)^2 else 0 := by
  split
  next h =>
    have p := (l.F u).posT h
    have e := sub_nonneg.mpr ht
    have x := (l.F u).x0 i
    have v := mul_nonneg (l.pos i hi) x
    have a := Family.extra (f:=l.F u) (g:=(l.remove i).F u) l.terms x _ v e hr
      (fun r _ => by simpa [Family.mass,F] using l.extra h 0 r)
      (fun r _ => by simpa [Family.mass,F] using l.extra h 1 r)
      (by
        intro j hj
        have h₁ := (l.Fremove i u) ▸ hj
        rw [Family.xeq _ hj,Family.xeq _ h]
        apply inv_anti₀ p
        exact sub_le_sub_right (early j (l.Fsub _ (mem_of_mem_erase h₁))) _)
    apply a.trans_eq
    rw [Family.xeq _ h]
    change 0 < l.T u i at p
    have z : l.T u i+(u-t) = l.T t i := by unfold T;ring
    change 2*(l.fee i*(l.T u i)⁻¹)*((l.T u i)⁻¹)^2*Wave.ray (l.T u i)⁻¹ 3 (u-t) r = _
    unfold Wave.ray Heat.G
    rw [← z,show 1+(u-t)*(l.T u i)⁻¹ = (l.T u i+(u-t))/l.T u i by field_simp,
      show -(l.T u i)⁻¹*r/((l.T u i+(u-t))/l.T u i) = -r/(l.T u i+(u-t)) by field_simp]
    field_simp
  next h =>
    have y : (l.remove i).F u = l.F u := by
      have k := (l.Fremove i u).trans (erase_eq_of_notMem h)
      unfold F at *
      congr 1
    rw [y,sub_self,abs_zero]

theorem drop (hi : i ∈ l.I) (early : ∀ j ∈ l.I, l.due i ≤ l.due j)
    (ht : t ≤ n) (a : l.active t) (hr : 0 ≤ r) :
    |l.P n 0 t r-(l.remove i).P n 0 t r| ≤ 2*l.fee i*Heat.G (l.T t i) r/(l.T t i) := by
  change |(∑ u ∈ Ico n l.endAt, (l.F u).solution l.terms 0 (u-t) r) -
    (∑ u ∈ Ico n l.endAt, ((l.remove i).F u).solution l.terms 0 (u-t) r)| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u hu => l.extra_bound hi early
    (ht.trans (Nat.cast_le.mpr (mem_Ico.mp hu).1)) hr).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have p := a.tp hi
  have g := G_pos p r
  have w := l.pos i hi
  refine (mul_le_mul_of_nonneg_right (count a ht hi) (by positivity)).trans_eq ?_
  field_simp

end Calendar
end BorderRank.Tripod.Capped.Rect.HeatFlow
