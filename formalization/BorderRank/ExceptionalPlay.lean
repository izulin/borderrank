import BorderRank.ExceptionalAction

/-! # Backward induction from the last possible test -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Stop
variable {k a n : ℕ} {c U R t s u b d : ℝ} {H : Arms} {w : ℝ × ℝ} {q x : Triple}
    {y : Position} {I : Type} {S : Finset I} {v : I → ℝ × ℝ} {l : I → ℕ} {as : List Move}

def scalar (k : ℕ) := 2^(rounds k*halvings k)*Stop.slots k+1
def cert (S : Finset I) (v : I → ℝ × ℝ) (l : I → ℕ) (x : Triple) :=
  ∃ i ∈ S, x = logs (v i) (l i)

theorem all_go {P : Position → Prop} (μ : Steering.Law Position) (h : ∀ x, P x) :
    μ.All P := by
  induction μ with
  | pure x => exact h x
  | split _ _ _ _ _ h₁ h₂ => exact ⟨h₁,h₂⟩

theorem expire (f : Cloud k a R c U H w t S v l) (y : Position) :
    value k H (target (start k a w) t) S v l 0 (rounds k*span k) y ≤ 0 := by
  have e : sum k H (target (start k a w) t) S v l (rounds k*span k) y ≤ 0 := by
    apply sum_nonpos
    intro i hi
    by_contra! hh
    have hp := pow_pos (poly_pos k) 6400
    have b := (f.toWindow.needs (f.ok i hi).2.2 (f.ok i hi).2.1).2
    linarith only [(clip_active hh).1,hp,b,f.room.toLarge.rounds_bound.1]
  rw [value,Nat.cast_zero,zero_mul,sub_zero]
  exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg e
    (pow_pos (poly_pos _) _).le).trans (abs_nonneg _))

theorem profile (f : Cloud k a R c U H w t S v l)
    (m : Histogram f.patch.dir (Stop.slots k)) (j n : ℕ) (h : j+n=rounds k) :
    2 ≤ m.lens (n*halvings k) 0 ∧ ∀ i, (scalar k:ℝ)*exp (-(j*span k)) ≤
      poly k * m.lens (n*halvings k) i := by
  have hu : 2 ≤ poly k*f.patch.dir.c := (by norm_num : (2:ℝ) ≤ 112).trans f.room.scale
  have p := m.window f.room.slots_le hu (n*halvings k) (j*halvings k)
  rw [← add_mul,add_comm n j,h,Nat.cast_mul,mul_assoc] at p
  exact p

theorem trial (f : Cloud k a R c U H w t S v l)
    (m : Histogram f.patch.dir (Stop.slots k)) (n j : ℕ) (h : j+n=rounds k) (y : Position) :
    Trial H k 7000 (scalar k) c U 1 (cert S v l) (target (start k a w) t)
      (m.lens (n*halvings k)) y
      (value k H (target (start k a w) t) S v l n (j*span k) y) := by
  induction n generalizing j y with
  | zero =>
    rw [Nat.add_zero] at h
    rw [h]
    exact .weaken (expire f y) (.miss _ _)
  | succ n ih =>
    have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (span_pos k).le
    by_cases hv : 0 < value k H (target (start k a w) t) S v l (n+1) (j*span k) y
    · by_cases ok : ∀ i ∈ S, ¬ near k H (target (start k a w) t)
          (logs (v i) (l i)) (j*span k) y
      · obtain ⟨as,hr,hg⟩ := segment f.room f.patch m (n*halvings k)
        rw [Nat.succ_mul]
        apply Trial.weaken (advance f hu hg ok)
        apply stages hr
        apply all_go
        intro x
        have e := ih (j+1) (by omega) x
        rw [Nat.cast_succ,add_mul,one_mul] at e
        exact e
      push Not at ok
      obtain ⟨i,hi,hm,ht⟩ := ok
      have he := safe f hu hv
      have a := clip_active hm
      exact .weaken he.2 (accept f.room f.patch (show cert S v l (logs (v i) (l i)) from
        ⟨i,hi,rfl⟩) he.1 ⟨a.1,ht⟩ (lag_bound f.room.toLarge f.toWindow.regular a.2.1 ht)
        (profile f m _ _ h))
    exact .weaken (le_of_not_gt hv) (.miss _ _)

end BorderRank.Exceptional.Planar
