import BorderRank.ExceptionalRoster
import BorderRank.ExceptionalPlay

/-! # Realizing an accepted deadline of the normalized stopping problem -/
noncomputable section
namespace BorderRank.Exceptional.Line
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar Stop Gauss
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {k a : ℕ} {H : Arms} {R c U t γ : ℝ} {S : Finset ℕ} {v : ℕ → ℝ} {j : ℕ → ℕ}

theorem receive (f : Cloud k a R c U H (1,γ) t S (fun i => (1,v i)) j)
    (imp : Implements f.toWindow) (r : Roster k) (eS : r.S = S)
    (em : ∀ l, r.T l = need k H (target (start k a (1,γ)) t) (logs (1,v l) (j l)) ∧
      r.m l = aimAt H (target (start k a (1,γ)) t) (logs (1,v l) (j l)))
    (m : Histogram f.patch.dir (Stop.slots k)) {i n : ℕ} {x : Position}
    (h : i+n=rounds k)
    (test : ∃ l ∈ (r.board i).S, (r.board i).τ l ≤ smooth k+span k ∧
      rad (r.m l) (atPoint H x) ≤ poly k^2 * (r.board i).τ l)
    (hu : |Stop.excess H (tick k i) x| ≤ poly k^2/8) :
    Trial H k 7000 (Planar.scalar k) c U 1 (Planar.cert S (fun i => (1,v i)) j)
      (target (start k a (1,γ)) t) (m.lens (n*halvings k)) x
      (exp (Stop.excess H (tick k i) x)) := by
  obtain ⟨l,hl,hT,hd⟩ := test
  rw [Roster.alive,eS,(em l).1] at hl
  let q := target (start k a (1,γ)) t
  let b := logs (1,v l) (j l)
  have hτ : (r.board i).τ l = need k H q b - tick k i := by
    change r.T l - _ = _
    rw [(em l).1]
  rw [hτ] at hT hd
  have e : rad (r.m l) (atPoint H x) = radial (z H) (lag H q b x) := by
    rw [rad,(em l).2,imp.distance]
    unfold q b
    ring
  rw [e] at hd
  exact Stop.accept f.room f.patch (show Planar.cert S (fun i => (1,v i)) j b from ⟨l,hl.1,rfl⟩)
    hu ⟨hl.2,hT⟩ (Stop.lag_bound f.room.toLarge f.toWindow.regular hd hT)
    (Planar.profile f m _ _ h)

end BorderRank.Exceptional.Line
