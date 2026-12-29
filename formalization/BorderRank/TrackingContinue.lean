import BorderRank.TrackingGoal

/-! Continuation value at the first test and after a correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
open scoped Classical
variable {s : Terrain} {D d j l n i r : ℕ} {x y : Position}

def reward (s : Terrain) (D r n : ℕ) (x : Position) (t : ℤ) :=
  s.A.value (s.award D t) r n x

theorem reward_nonneg (s : Terrain) (D r n : ℕ) (x : Position) (t : ℤ) :
    0 ≤ s.reward D r n x t := (s.A.bounded _ _ _ (s.bounded_award _ _)).1

theorem trial {v : Triple} (a : Pattern v s.A.r)
    (hn : 1 ≤ n) (hl : n ≤ s.A.L) (x : Position)
    {f : Position → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (pf : ∀ y, 0 ≤ f y) (h : ∀ y, Typical v n 100000 x y → w ≤ f y) :
    w/2 ≤ (a.law s.A.δ n x).expect f := by
  obtain ⟨he,hb⟩ := s.mesh_bounds hl
  have b := a.miss x hn he s.pos hb (by norm_num : (4:ℝ) ≤ 100000)
  have eq := (a.law s.A.δ n x).mono (f := fun y => w - w*mark (¬ Typical v n 100000 x y))
    (g:=f) (fun y => by
      by_cases hy : Typical v n 100000 x y
      · simpa [mark,hy] using h y hy
      simpa [mark,hy] using pf y)
  rw [Law.expect_sub,Law.expect_const,Law.expect_mul] at eq
  linarith only [eq,mul_le_mul_of_nonneg_left b hw,hw]

namespace Safe
variable (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l)
include w kl

theorem cash {q : ℝ} (hq : 0 ≤ q) (hi : i < s.b)
    (good : Typical s.g.z (s.testAt j l n x i) 100000 x y)
    (next : ∀ z, s.Safe (d+1) (s.start j l i) l (n+s.testAt j l n x i+l^2) z →
      q ≤ ∑ t ∈ s.zone (s.start j l i) l z, s.reward D r (n+s.testAt j l n x i+l^2) z t) :
    q/2 ≤ ∑ t ∈ s.zone j (s.b*l) x,
      mark (s.detects (s.start j l i) l t y) * s.reward D (r+1) (n+s.testAt j l n x i) y t := by
  have h := (wait_bounds w kl hi.le good).2.1
  have e := (fix_size kl h).2.1
  obtain ⟨a⟩ := pattern_exists s.g s.c e s.large
  have v := w.rest kl hi.le
  have hl : 1 ≤ l^2 := by
    have hp : 0 < l := (Nat.cast_pos.mp s.kpos).trans_le kl
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let T := s.zone j (s.b*l) x
  let m := n+s.testAt j l n x i
  let f := fun z => ∑ t ∈ T, mark (s.detects (s.start j l i) l t y)*s.reward D r (m+l^2) z t
  have ps (z : Position) (t : ℤ) : 0 ≤
      mark (s.detects (s.start j l i) l t y)*s.reward D r (m+l^2) z t :=
    mul_nonneg (mark_pos _) (s.reward_nonneg ..)
  have p : q/2 ≤ (a.law s.A.δ (l^2) y).expect f := by
    apply trial a hl (by omega) y hq (fun z => sum_nonneg (fun t _ => ps z t))
    intro z hz
    obtain ⟨c,sub,hit⟩ := w.child kl hi good hz
    apply (next z c).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => ps z t))
    exact sum_le_sum (fun t ht => by simp [mark,hit t ht,m])
  unfold f at p
  rw [Law.expect_sum] at p
  apply p.trans
  apply sum_le_sum
  intro t _
  rw [Law.expect_mul]
  apply mul_le_mul_of_nonneg_left _ (mark_pos _)
  exact s.A.defer (s.award D t) r m y a (by unfold m;omega)

theorem good_test (a : Pattern s.g.z s.A.r)
    {q : ℝ} (hq : 0 ≤ q) (hi : i < s.b)
    (next : ∀ z, s.Safe (d+1) (s.start j l i) l (n+s.testAt j l n x i+l^2) z →
      q ≤ ∑ t ∈ s.zone (s.start j l i) l z, s.reward D r (n+s.testAt j l n x i+l^2) z t) :
    (a.law s.A.δ (s.testAt j l n x i) x).expect (fun y =>
      mark (¬ q/2 ≤ ∑ t ∈ s.zone j (s.b*l) x,
      mark (s.detects (s.start j l i) l t y) * s.reward D (r+1) (n+s.testAt j l n x i) y t)) ≤
      1/2 := by
  have h := w.rest kl hi.le
  have e := s.mesh_bounds (show s.testAt j l n x i ≤ s.A.L by omega)
  have b := a.miss x (w.time_bound kl hi.le).1 e.1 s.pos e.2 (by norm_num : (4:ℝ) ≤ 100000)
  apply le_trans _ (b.trans (by norm_num))
  apply Law.mono
  intro y
  have impl {P Q : Prop} (h : P → Q) : mark (¬Q) ≤ mark (¬P) := by
    unfold mark;split_ifs <;> first | linarith | tauto
  exact impl (fun h => w.cash kl hq hi h next)

end Safe
end BorderRank.Tracking.Terrain
