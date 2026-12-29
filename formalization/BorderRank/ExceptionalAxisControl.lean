import BorderRank.ExceptionalAxisEstimate

noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Axis
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {v : Pt}
  {x : Position} {μ : Steering.Law Position}


variable (w : Window k a R c U H (1,γ) t) (large : threshold c ≤ poly k)
include w large

theorem implement (m : Histogram w.patch.dir (Stop.slots k)) (j : ℕ) (v : Pt)
    (small : ‖v‖ ≤ 1/poly k) :
    ∃ as, Ready (m.lens (j+halvings k)) (m.lens j) as ∧
      ∀ x, Estimates k H γ v x (Move.run as x) := by
  have hd := move_total H v
  have hs : ‖move H v‖ ≤ c := by
    apply (move_le H v).trans (small.trans _)
    rw [div_le_iff₀ (poly_pos k)]
    linarith only [w.room.scale]
  have hs' := hs.trans (show c ≤ 1 by linarith [w.patch.small])
  obtain ⟨s⟩ := m.phase w.room.slots_le (halvings_min k) j hd hs
  refine ⟨_,s.ready,?_⟩
  intro x
  have est := s.estimates hd hs' w.room.eps_small (span_one k) x
  refine ⟨path w large est,mean w large est,cross w large est,price w large est,?_⟩
  have ub := Variance.price s hd hs' w.room.eps_small (span_one k) (move_half H v) x
  have he := eps_pos k
  exact ub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (charge large)
    (show 0 ≤ ‖v‖^2+span k^2*‖v‖^4+eps k by positivity)))

end Axis

theorem axis_control : AxisControl := by
  intro R c _
  refine ⟨Axis.threshold c,?_⟩
  intro k a U t γ H hl w
  exact ⟨Axis.aim_zero w,Axis.distance w,Axis.implement w hl⟩

end BorderRank.Exceptional.Line
