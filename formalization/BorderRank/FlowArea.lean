import BorderRank.FlowMotion
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

namespace Region
variable (w : Region s l r n)
include w

theorem active : l.active n := fun i hi => by linarith [w.minT i hi,l.base]
theorem time (hi : i ∈ l.I) : 0 < l.T n i := w.active.tp hi
theorem size : s.O 6400 r := B.of_pos w.low (by rw [← w.rad];linarith [l.base])
theorem win (hi : i ∈ l.I) : Window s l.b (l.T n i) r :=
  ⟨l.base,w.active i hi,w.low,w.rad,(s.mono (by decide)).trans (w.window i hi)⟩
theorem invT (hi : i ∈ l.I) : s.O (-6399) (l.T n i)⁻¹ :=
  B.of_pos (inv_pos.mpr (w.time hi)).le ((inv_anti₀ (s.pp _) (w.window i hi)).trans_eq
    (s.invP _))

theorem Mp (j : ℕ) : 0 < l.M n r j :=
  sum_pos (fun _ e => mul_pos (mul_pos (w.fee _ e) (G_pos (w.time e) r))
    (pow_pos (inv_pos.mpr (w.time e)) _)) w.nn

theorem ratio : s.O (-6399) (l.M n r 1/l.M n r 0) := by
  apply B.of_pos (div_pos (w.Mp _) (w.Mp _)).le
  rw [div_le_iff₀ (w.Mp _),Calendar.M,Calendar.M,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_one,pow_zero,mul_one,mul_comm (s.p _)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (w.invT hi).abs)
    (mul_pos (w.fee _ hi) (G_pos (w.time hi) r)).le

theorem after (hi : i ∈ l.I) (ht : s.O 760 (t-n)) :
    l.T n i/2 ≤ l.T t i ∧ l.b ≤ l.T t i ∧ (l.T t i)⁻¹ ≤ 2*(l.T n i)⁻¹ := by
  have k := ht.abs.trans (show s.p 760 ≤ s.p 6399/4 by
    linarith only [(s.grow 760).trans (s.mono (show (760:ℤ)+1 ≤ 6399 by decide)),s.pp 760])
  have v : l.T n i*3/4 ≤ l.T t i := by
    have g := w.window i hi
    unfold Calendar.T at *
    linarith [abs_le.mp k]
  have p := w.time hi
  have f : 0 < l.T t i := by linarith
  refine ⟨by linarith,by linarith [w.minT i hi,l.base],?_⟩
  field_simp
  linarith

theorem band (ht : s.O 760 (t-n)) : l.active t :=
  fun _ hi => (w.after hi ht).2.1

end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
