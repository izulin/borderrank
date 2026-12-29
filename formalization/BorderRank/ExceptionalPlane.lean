import BorderRank.ExceptionalInitial

/-! # The planar count and its almost-everywhere consequence -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Stop Filter
universe u
variable {k a : ℕ} {c U R t : ℝ} {H : Arms} {w : ℝ × ℝ}
    {I : Type} {S : Finset I} {v : I → ℝ × ℝ} {l : I → ℕ}

theorem initial (f : Cloud k a R c U H w t S v l) (hs : 1 ≤ (S.card:ℝ)) :
    Stop.level S.card 1 (radius k) / (radius k*poly k^7000) ≤
      value k H (target (start k a w) t) S v l (rounds k) 0 first := by
  have he : Stop.excess H 0 first = 0 := by
    simp [Stop.excess,first,rate_eq,dot]
  rw [value,he,abs_zero]
  apply initial_aux f.room.big (radius_pos _) hs (budget f.room.toLarge)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => start_moment f.toWindow (f.ok i hi).2.2 (f.ok i hi).2.1

theorem hit (f : Cloud k a R c U H w t S v l) (hs : 1 ≤ (S.card:ℝ)) :
    Hit H k 7000 c U 1 (cert S v l) (target (start k a w) t)
      (Stop.level S.card 1 (radius k)) := by
  obtain ⟨m⟩ := histogram (g:=f.patch.dir) f.room.slots_le
  have e := m.profile (rounds k*halvings k)
  have tr := trial f m (rounds k) 0 (Nat.zero_add _) first
  rw [Nat.cast_zero,zero_mul] at tr
  refine ⟨f.toWindow.goal.1,scalar k,_,Nat.succ_pos _,e.1,?_,
    f.room.toLarge.init_slots.trans (exp_le_exp.mpr f.toWindow.goal.2),
    .weaken (initial f hs) tr⟩
  rw [← Fin.sum_univ_three]
  exact e.2.le

theorem plane_hitting : PlaneHitting := by
  intro n T _
  have hR : 1 ≤ (n:ℝ)+2 := by linarith
  have pc : 0 < floorMass (n+2) := by unfold floorMass; positivity
  refine ⟨1,7000,?_⟩
  filter_upwards [room_eventually hR pc T] with k hk
  intro a ha w hw h hz patch S v l hs ok
  have large (w) (hw : w ∈ sheet n) : Zone (n+2) w :=
    ⟨by linarith,(one_div_le_one_div_of_le (by positivity) (by linarith)).trans hw.1,
      by linarith [hw.2.1],by linarith [hw.2.2]⟩
  refine ⟨start k a w,?_⟩
  intro t ht
  have f : Cloud k a (n+2) (floorMass (n+2)) T h w t S v l := by
    refine ⟨⟨hk,ha,large _ hw,hz,patch,ht⟩,fun i hi => ?_,?_⟩
    · have b := ok i hi
      exact ⟨large _ b.1,b.2.1,b.2.2.2⟩
    intro i hi j hj e
    exact (ok _ hi).2.2.1.symm.trans (e.trans (ok _ hj).2.2.1)
  change radius k^1 ≤ (S.card:ℝ) at hs
  rw [pow_one] at hs
  have x := hit f (hk.toLarge.radius_one.trans hs)
  change Hit _ _ _ _ _ _ (cert S v l) _ (Stop.level _ 1 (radius k^1))
  rwa [pow_one]

theorem count : PlaneCount.{u} := plane_count plane_hitting

end BorderRank.Exceptional.Planar
