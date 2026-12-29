import BorderRank.SteeringShapeStation
import BorderRank.SteeringMartingaleShapeSuccess

/-! Fixed-scale station bound in every direction. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border GoodPath.Shape
universe u

theorem deliver (F : Type u) [Field F] [Infinite F] (g : Direction)
    (n k₀ d : ℕ) (B : ℝ) (hn : 2*Clock.R k₀ ≤ n)
    (hk : 200 ≤ k₀) (hk' : g.kmin ≤ k₀) (hd : 10 ≤ d) (hd' : g.dmin ≤ d)
    (ht : Frame.cost g.κ ≤ d) (hB : g.Bmin ≤ B) :
    ∃ a w o H K, 4 ≤ H ∧ H ≤ K ∧ (∀ i, H^2 ≤ w i) ∧ (∀ i, 1 ≤ a i) ∧
      (∀ i, ∃ x : ℝ, side g.z i*Phase.paid (n*log 2) (Clock.R k₀*log 2) - margin g k₀ d B ≤ x ∧
        ⌊exp x⌋₊ ≤ w i) ∧ Ranked (budget g B d*2^n) (station F a w o H K) := by
  obtain ⟨p,first,more⟩ := Clock.route hn
  obtain ⟨_,⟨b⟩,success⟩ := success_exists g p hk' hd' hB
    (le_refl 0) (le_refl 0) g.δmax_pos.le
  exact from_paths F b hn hk hd ht le_rfl le_rfl first more success

end BorderRank.Steering.Frame.Shape
