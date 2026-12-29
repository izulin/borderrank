import BorderRank.TrackingTerrain

/-! The time of each test is determined at the beginning of the run,
before the width translation is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
variable {d j l n i h : ℕ} {x : Position} {s : Terrain}

def testAt (s : Terrain) (j l n : ℕ) (x : Position) (i : ℕ) :=
  ⌊(s.due (s.start j l i) n (s.center j x) - 7/2*(l:ℝ)^2)/log 2⌋₊

namespace Safe

variable (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l)
include w

theorem space_start (hi : i ≤ s.b) : s.start j l i ≤ s.N := by
  apply le_trans _ w.space
  rw [start,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

theorem space_child (hi : i < s.b) : s.start j l i + l*s.k ≤ s.N := by
  simpa only [start,Nat.succ_mul,add_assoc] using w.space_start hi

theorem step_time (hi : i ≤ h) (hu : h ≤ s.b) (t : ℝ) :
    ((h:ℝ)-i)*l*s.k/2 ≤
      s.due (s.start j l h) n t - s.due (s.start j l i) n t ∧
    s.due (s.start j l h) n t - s.due (s.start j l i) n t ≤ 3*((h:ℝ)-i)*l*s.k := by
  have he : s.start j l i ≤ s.start j l h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  have hl := s.clock _ _ he (w.space_start hu)
  unfold due start at *
  push_cast at hl ⊢
  constructor <;> linarith only [hl]

theorem step_width (hi : i ≤ h) (hu : h ≤ s.b) :
    s.ε*((h:ℝ)-i)*l ≤ s.width (s.start j l i) - s.width (s.start j l h) ∧
    s.width (s.start j l i) - s.width (s.start j l h) ≤ 2*((h:ℝ)-i)*l := by
  have he : s.start j l i ≤ s.start j l h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  have hl := s.drift _ _ he (w.space_start hu)
  unfold start at hl ⊢
  push_cast at hl ⊢
  constructor <;> apply le_of_mul_le_mul_left _ s.kpos <;> linarith only [hl]

theorem before (hi : i ≤ s.b) :
    2*((s.b:ℝ)*l)^2 ≤ s.due (s.start j l i) n (s.center j x) ∧
    s.due (s.start j l i) n (s.center j x) ≤ 7*((s.b:ℝ)*l)^2 := by
  have r := w.step_time (Nat.zero_le _) hi (s.center j x)
  have a := w.low
  have b := w.high
  rw [show s.start j l 0 = j by simp [start],Nat.cast_zero,sub_zero] at r
  push_cast at a b
  have t : (i:ℝ)*l ≤ s.b*l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
  have u := mul_le_mul t (Nat.cast_le.mpr w.large : (s.k:ℝ) ≤ (↑(s.b*l:ℕ):ℝ))
    (Nat.cast_nonneg _) (by positivity)
  push_cast at u
  constructor <;> linarith only [r,a,b,u,show 0 ≤ (i:ℝ)*l*s.k by positivity]


theorem room (hi : i ≤ s.b) :
    7/2*(l:ℝ)^2 ≤ s.due (s.start j l i) (n+s.testAt j l n x i) (s.center j x) ∧
    s.due (s.start j l i) (n+s.testAt j l n x i) (s.center j x) ≤ 7/2*(l:ℝ)^2+1 := by
  let a := s.due (s.start j l i) n (s.center j x) - 7/2*(l:ℝ)^2
  have hp : 0 < log 2 := by linarith [Clock.logtwo.1]
  have z : 0 ≤ a := by
    have h : (16:ℝ)^2 ≤ (s.b:ℝ)^2 := pow_le_pow_left₀ (by norm_num) s.b16 2
    unfold a
    linarith only [(w.before hi).1,mul_le_mul_of_nonneg_right h (sq_nonneg (l:ℝ)),
      sq_nonneg (l:ℝ)]
  have l₁ : (s.testAt j l n x i:ℝ)*log 2 ≤ a :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg z hp.le))
  have l₂ : a < ((s.testAt j l n x i:ℝ)+1)*log 2 :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  unfold a due at l₁ l₂
  unfold due;push_cast
  constructor <;> linarith only [l₁,l₂,Clock.logtwo.2]

include kl

theorem time_bound (hi : i ≤ s.b) :
    1 ≤ s.testAt j l n x i ∧ s.testAt j l n x i ≤ 14*(s.b*l)^2 := by
  have r := w.room hi
  have a := w.before hi
  have u : (16:ℝ)^2 ≤ (s.b:ℝ)^2 := pow_le_pow_left₀ (by norm_num) s.b16 2
  have l₁ : 1 ≤ (l:ℝ)^2 := one_le_pow₀ (by linarith [s.kBig,(Nat.cast_le (α:=ℝ)).mpr kl])
  unfold due at r a
  push_cast at r
  constructor
  · by_contra! e
    rw [Nat.eq_zero_of_le_zero (show _ ≤ 0 from Nat.le_of_lt_succ e),Nat.cast_zero] at r
    linarith only [r,a,l₁,mul_le_mul_of_nonneg_right u (sq_nonneg (l:ℝ))]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [r,a,l₁,mul_le_mul_of_nonneg_left Clock.logtwo.1
    (Nat.cast_nonneg (s.testAt j l n x i))]

theorem rest (hi : i ≤ s.b) :
    n+s.testAt j l n x i+l^2 + 32*l^2 ≤ s.A.L := by
  have h := Nat.mul_le_mul_right (l^2) (Nat.pow_le_pow_left s.branch 2)
  rw [← Nat.mul_pow s.b] at h
  have a := w.time
  have b := (w.time_bound kl hi).2
  omega

theorem gap (hi : i < h) (hu : h ≤ s.b) :
    s.testAt j l n x i < s.testAt j l n x h ∧
    (s.testAt j l n x h:ℝ)-s.testAt j l n x i ≤ 8*((h:ℝ)-i)*l*s.k := by
  have r := w.room hu
  have t := w.room (hi.le.trans hu)
  have a := w.step_time hi.le hu (s.center j x)
  have v : (i:ℝ)+1 ≤ h := by exact_mod_cast hi
  have l₁ : (4:ℝ) ≤ l := by linarith [s.kBig,(Nat.cast_le (α:=ℝ)).mpr kl]
  have ll : 4 ≤ ((h:ℝ)-i)*l*s.k :=
    (show (4:ℝ) = 1*4*1 by norm_num).le.trans
      (mul_le_mul (mul_le_mul (by linarith) l₁ (by norm_num) (by linarith))
        (by linarith [s.kBig]) (by norm_num) (by exact mul_nonneg (by linarith) (by positivity)))
  unfold due at r t a
  push_cast at r t
  have hp : 0 < log 2 := by linarith [Clock.logtwo.1]
  have e : (s.testAt j l n x i:ℝ) < s.testAt j l n x h := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [r,t,a,ll]
  exact ⟨Nat.cast_lt.mp e,by linarith only [r,t,a,ll,
    mul_le_mul_of_nonneg_left Clock.logtwo.1 (sub_nonneg.mpr e.le)]⟩

theorem mono (i h : ℕ) (hi : i ≤ h) (hu : h ≤ s.b) :
    s.testAt j l n x i ≤ s.testAt j l n x h := by
  rcases hi.eq_or_lt with rfl|t
  · exact le_rfl
  exact (w.gap kl t hu).1.le

end Safe
end BorderRank.Tracking.Terrain
