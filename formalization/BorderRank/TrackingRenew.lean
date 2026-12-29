import BorderRank.TrackingHalving

/-! The constant paid at each restart. Polynomial sizes cancel because
the two runs share the same remaining time. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {A : Arena} {D u m d n h b : ℕ} {G : ℝ}
    (p : Tape A D) (hg : 0 ≤ G)

theorem credit_restart (A : Arena) (D : ℕ) (G : ℝ) (d m : ℕ) :
    credit A D G (d+1) m = lossRatio * credit A D G d m := by
  rw [credit,credit,pow_succ]
  ring

theorem fraction_cost {r : ℕ} (p : 128 ≤ r) :
    (r:ℝ) ≤ 32*(r/16:ℕ) := by exact_mod_cast (show r ≤ 32*(r/16) by omega)

namespace Tape

include p hg

theorem renew {x : Position} (a a' : Allowed A.r) (hu : u ≤ m) (hm : m ≤ A.L*A.r)
    (hx : Valid D m x) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    {s : Node → Prop} (hs : s (state A D G d m m (a'.poly h) x v)) :
    Action g (state A D G (d+1) u m (a.poly h) x v) s (fee D G) := by
  have hH := (p.height_bound hm).2.2.1
  have hp : 0 < height D m := by omega
  have hr := p.high
  have pr : 0 < A.r := by omega
  obtain ⟨c,l⟩ := p.credit_bound hm hg d
  have ev := mul_nonneg c hv.1
  apply Action.renew (p.cash a hm hx v) (show 0 < readers D from Nat.mul_pos (by norm_num)
    (pow_pos p.pos _)) (b:=state A D G d m m (a'.poly h) x v)
    hp _ _ (a'.poly_size h).le _ _ hs
  · change channel D m m = _
    simp [channel,state]
  · intro i
    simp only [Node.w,state]
    linarith only [Nat.mul_le_mul_left (actual (logReserve D m) x i) (p.channel_bound hu hm).1]
  · refine ⟨ev,by positivity,?_⟩
    simp only [state,credit_restart]
    push_cast
    have e : (A.r:ℝ)*216*lossRatio*25^3 ≤ (A.r/16:ℕ) := by
      unfold lossRatio
      linarith only [fraction_cost hr,Nat.cast_nonneg (α:=ℝ) A.r]
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg ev
      (show 0 ≤ (2:ℝ)^h * (height D m:ℝ)^6 by positivity))]
  exact (mul_le_of_le_one_right c hv.2).trans (l.trans (p.fee_le hg))

end Tape
end BorderRank.Tracking
