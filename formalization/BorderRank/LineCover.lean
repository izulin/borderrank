import BorderRank.LineHitting
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Steering Real Finset Planar Stop Gauss
open Tripod.Capped.Heat (Scale)
open Tripod.Capped.Heat.Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {k : ℕ} {u : Mix ℕ} {H : Arms} {μ : Law Position} {x : Position} {X Y m : Pt}
  {v s γ : ℝ}
open Tripod.Walk Tripod.Capped GoodPath Filter
variable {a : ℕ} {R c U t : ℝ} {S : Finset ℕ} {w : ℕ → ℝ} {j : ℕ → ℕ}

theorem cover (go : Success) : LineHitting := by
  intro n T _
  have hR : 1 ≤ (n:ℝ)+2 := by linarith
  have pc : 0 < floorMass (n+2) := by unfold floorMass; positivity
  obtain ⟨L,run⟩ := axis_control (n+2) _ pc
  refine ⟨1,7000,?_⟩
  filter_upwards [room_eventually hR pc T,poly_large.eventually (eventually_ge_atTop L),
    (tendsto_log_atTop.comp poly_large).eventually (eventually_ge_atTop (10^9))]
    with k hk hu hv
  intro a ha w hw h hz patch S v l hs ok
  refine ⟨start k a (1,w),?_⟩
  intro t ht
  have f : Cloud k a (n+2) (floorMass (n+2)) T h (1,w) t S (fun i => (1,v i)) l := by
    refine ⟨⟨hk,ha,line_zone hw,hz,patch,ht⟩,fun i hi => ?_,?_⟩
    · have b := ok i hi
      exact ⟨line_zone b.1,by simp [Prod.dist_eq,dist_nonneg,b.2.1],b.2.2.2⟩
    intro i hi j hj e
    exact (ok _ hi).2.2.1.symm.trans ((congrArg Prod.snd e).trans (ok _ hj).2.2.1)
  change radius k^0 ≤ (S.card:ℝ) at hs
  rw [pow_zero] at hs
  have y : 1/2 < w := by linarith [hw.1,show 0 < 1/((n:ℝ)+1) by positivity]
  change Hit _ _ _ _ _ _ (cert S (fun i => (1,v i)) l) _ (Stop.level _ _ (radius k^0))
  rw [pow_zero]
  exact hit go f (run hu f.toWindow) (by exact_mod_cast hs) y hv
end BorderRank.Exceptional.Line
