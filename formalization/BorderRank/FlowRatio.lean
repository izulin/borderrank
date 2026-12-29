import BorderRank.FlowArea
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m u i j : ℕ} {r t x z h k a v : ℝ}

theorem around {i : ℤ} (p : s.O i (x-r)) (h : z ∈ Set.uIcc r x) : s.O i (z-r) := by
  apply p.dom
  rcases Set.mem_uIcc.mp h with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]

theorem almost (h : s.O (-2300) (x-1)) : s.O 1 x ∧ 1/2 ≤ x := by
  have v := abs_le.mp h.short
  exact ⟨B.scalar _ (abs_le.mpr (by constructor <;> linarith)),by linarith⟩

namespace Region
variable (w : Region s l r n)
include w

theorem gchange (hi : i ∈ l.I) (ht : s.O 760 (t-n)) (hx : s.O 4000 (x-r)) :
    s.O (-2320) ((Heat.G (l.T t i) x) / (Heat.G (l.T n i) r) - 1) ∧
    s.O (-2320) (l.T n i/l.T t i-1) := by
  have a := w.time hi
  have b := (w.band ht).tp hi
  have inv : s.O (-6398) (l.T t i)⁻¹ :=
    ((B.scalar 2).left (w.invT hi)).up.dom (by
      rw [abs_of_pos (inv_pos.mpr b),abs_of_pos (by positivity : 0 < 2*(l.T n i)⁻¹)]
      exact (w.after hi ht).2.2)
  have sub : l.T n i - l.T t i = t-n := by unfold Calendar.T; ring
  have dif : s.O (-5600) (l.T n i/l.T t i-1) :=
    (ht.left inv).up.eq (by rw [← sub];field_simp)
  let y := -x/l.T t i - -r/l.T n i
  have hy : s.O (-2390) y :=
    ((hx.left inv).neg.diff ((w.size.left (w.invT hi)).left dif)).up.eq (by unfold y;field_simp;ring)
  have he : s.O (-2380) (exp y-1) := by
    have e := abs_exp_sub_one_sub_id_le (x:=y) (by linarith [hy.short])
    exact ((hy.sq.dom (y:=exp y-1-y) (e.trans (le_abs_self _))).sum hy).up.eq (by ring)
  refine ⟨?_,dif.up (j:=-2320)⟩
  apply ((he.left (almost (dif.up (j:=-2300))).1).sum dif).up.eq
  unfold Heat.G y
  rw [exp_sub]
  field_simp
  ring
end Region
end BorderRank.Tripod.Capped.Rect.HeatFlow
