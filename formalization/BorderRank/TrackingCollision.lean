import BorderRank.TrackingChild

/-! Two width tests r positions apart have displacement linear in r,
whereas the fourth moment of the fluctuations is quadratic in r.
The resulting collision bound is summable. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
open scoped Classical
variable {d j l n i h : ℕ} {x y z : Position} {s : Terrain}

def collision (ε : ℝ) := 2*(10^10/ε)^4

theorem collision_pos {ε : ℝ} (e : 0 < ε) : 0 < collision ε := by unfold collision;positivity

def tolerance (ε r : ℝ) := ε*√r/10^6

theorem rate {ε : ℝ} (e : 0 < ε) (hi : i < h) :
    (10000/tolerance ε ((h:ℝ)-i))^4 ≤ collision ε * Scan.weight i h := by
  have p : 0 < (h:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Scan.weight_le hi) (collision_pos e).le)
  rw [tolerance,collision]
  have sr := sqrt_pos.mpr p
  field_simp
  rw [show √((h:ℝ)-i)^4 = ((h:ℝ)-i)^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt p.le]]
  linarith

namespace Safe
variable (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l)
include w kl

theorem disjoint (hi : i < h) (hu : h ≤ s.b)
    (r : 10000 ≤ tolerance s.ε ((h:ℝ)-i))
    (t : ℤ) (t₁ : s.detects (s.start j l i) l t y) (t₂ : s.detects (s.start j l h) l t z)
    (u : Typical s.g.z (s.testAt j l n x h - s.testAt j l n x i)
      (tolerance s.ε ((h:ℝ)-i)) y z) : False := by
  let m := s.testAt j l n x h - s.testAt j l n x i
  obtain ⟨lt,gap⟩ := w.gap kl hi hu
  have le : (m:ℝ) ≤ 8*((h:ℝ)-i)*l*s.k := by
    rwa [show (m:ℝ) = (s.testAt j l n x h:ℝ) - (s.testAt j l n x i:ℝ) from Nat.cast_sub lt.le]
  have pm : 1 ≤ m := Nat.sub_pos_of_lt lt
  have pr : 0 < (h:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hi)
  have er := s.slope.1
  have b : √(m:ℝ) ≤ 3*√((h:ℝ)-i)*l := by
    rw [sqrt_le_iff,mul_pow,mul_pow,sq_sqrt pr.le]
    refine ⟨by positivity,?_⟩
    have t := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr kl)
      (show 0 ≤ ((h:ℝ)-i)*l by positivity)
    linarith only [le,t,show 0 ≤ ((h:ℝ)-i)*l^2 by positivity]
  have e : 10^20 ≤ s.ε*((h:ℝ)-i) := by
    unfold tolerance at r
    have t := pow_le_pow_left₀ (by norm_num) r 2
    rw [div_pow,mul_pow,sq_sqrt pr.le] at t
    have p : s.ε^2 ≤ s.ε := by nlinarith [s.slope.2]
    linarith only [t,mul_le_mul_of_nonneg_right p pr.le]
  have short : |s.short z-s.short y| ≤ s.ε*((h:ℝ)-i)*l/2 := by
    refine (u.untilted s.c pm (by linarith)).2.2.trans ?_
    refine (mul_le_mul_of_nonneg_left b (by linarith :
      0 ≤ 1000*tolerance s.ε ((h:ℝ)-i))).trans ?_
    unfold tolerance
    have a := congrArg (fun r : ℝ => s.ε*r*l) (sq_sqrt pr.le)

    linarith only [a,show 0 ≤ s.ε*((h:ℝ)-i)*l by positivity]
  have pl := s.kpos.trans_le ((Nat.cast_le (α:=ℝ)).mpr kl)
  unfold detects center at t₁ t₂
  linarith only [abs_le.mp t₁,abs_le.mp t₂,abs_le.mp short,(w.step_width hi.le hu).1,
    mul_le_mul_of_nonneg_right e pl.le,pl]

theorem collide (a : Pattern s.g.z s.A.r) (T : Finset ℤ) (hi : i < h) (hu : h ≤ s.b)
    (y : Position) :
    (a.law s.A.δ (s.testAt j l n x h - s.testAt j l n x i) y).expect (fun z =>
      mark (∃ t ∈ T, s.detects (s.start j l i) l t y ∧ s.detects (s.start j l h) l t z)) ≤
      collision s.ε * Scan.weight i h := by
  have ht := w.gap kl hi hu
  have he := w.rest kl hu
  have hm := s.mesh_bounds (show s.testAt j l n x h - s.testAt j l n x i ≤ s.A.L by omega)
  apply le_trans _ (rate s.slope.1 hi)
  by_cases r : 10000 ≤ tolerance s.ε ((h:ℝ)-i)
  · apply le_trans _ (a.miss y (Nat.sub_pos_of_lt ht.1) hm.1 s.pos hm.2 (by linarith))
    apply Law.mono
    intro z
    have e : (∃ t ∈ T, s.detects (s.start j l i) l t y ∧ s.detects (s.start j l h) l t z) →
        ¬ Typical s.g.z (s.testAt j l n x h - s.testAt j l n x i)
          (tolerance s.ε ((h:ℝ)-i)) y z :=
      fun ⟨t,_,u,v⟩ => w.disjoint kl hi hu r t u v
    unfold mark
    split_ifs <;> first | linarith | exact False.elim (e ‹∃ t ∈ T, _› ‹Typical _ _ _ _ _›)
  have p : 0 < tolerance s.ε ((h:ℝ)-i) := by
    have a := s.slope.1
    have b : 0 < (h:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hi)
    unfold tolerance
    positivity
  apply le_trans (b:=1)
  · simpa using (a.law s.A.δ (s.testAt j l n x h - s.testAt j l n x i) y).mono
      (g:= fun _ => 1) (f:=fun z => mark (∃ t ∈ T, s.detects (s.start j l i) l t y ∧
      s.detects (s.start j l h) l t z)) (fun _ => mark_hi _)
  exact one_le_pow₀ ((one_le_div p).mpr (le_of_not_ge r))

end Safe
end BorderRank.Tracking.Terrain
