import BorderRank.TrackingTests

/-! A single tilted run cancels the imbalance. The price error is
uniform because the third price is bounded by eight over k. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
variable {d j l n i : ℕ} {x y z : Position} {s : Terrain}

def fixAt (s : Terrain) (l : ℕ) (y : Position) := -s.long y/(2*((↑(l^2:ℕ):ℝ)*log 2))

theorem wait_bounds (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l) (hi : i ≤ s.b)
    (h : Typical s.g.z (s.testAt j l n x i) 100000 x y) :
    |s.price y-s.price x-s.testAt j l n x i * log 2| ≤ 10^8 ∧
    |s.long y| ≤ 10^10*s.b*l ∧ |s.short y-s.short x| ≤ 10^9*s.b*l := by
  have u := w.time_bound kl hi
  obtain ⟨a,b,c⟩ := h.untilted s.c u.1 (by norm_num)
  have eb : √(s.testAt j l n x i:ℝ) ≤ 4*s.b*l := by
    rw [sqrt_le_iff]
    have z : (s.testAt j l n x i:ℝ) ≤ (↑(14*(s.b*l)^2:ℕ):ℝ) := by exact_mod_cast u.2
    push_cast at z
    exact ⟨by positivity,by linarith only [z,sq_nonneg ((s.b:ℝ)*l)]⟩
  have t := w.ratio
  unfold price long short at *
  push_cast at t
  refine ⟨by linarith only [a],?_,by linarith only [eb,c,sqrt_nonneg (s.testAt j l n x i:ℝ)]⟩
  rw [abs_le]
  constructor <;> linarith only [eb,abs_le.mp b,abs_le.mp t,sqrt_nonneg (s.testAt j l n x i:ℝ)]

theorem fix_size (kl : s.k ≤ l) (hy : |s.long y| ≤ 10^10*s.b*l) :
    |s.fixAt l y| * l ≤ 10^10*s.b ∧ |s.fixAt l y| ≤ 1/8 ∧
    (↑(l^2:ℕ):ℝ) * log 2 * s.fixAt l y ^ 2 ≤ s.k := by
  have le : (s.k:ℝ) ≤ l := by exact_mod_cast kl
  have pl := s.kpos.trans_le le
  have hp : 0 < log 2 := by linarith [Clock.logtwo.1]
  have lp : 0 < l := Nat.cast_pos.mp pl
  have b := s.b16
  have h : |s.fixAt l y| * l ≤ 10^10*s.b := by
    rw [fixAt,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*((↑(l^2:ℕ):ℝ)*log 2))]
    push_cast
    field_simp
    linarith only [hy,mul_le_mul_of_nonneg_left Clock.logtwo.1
      (show 0 ≤ (s.b:ℝ)*l by positivity)]
  have h₂ : |s.fixAt l y| ≤ 1/8 := by
    apply le_of_mul_le_mul_right _ pl
    linarith only [h,s.scaleR,le,b,sq_nonneg ((s.b:ℝ)-1)]
  refine ⟨h,h₂,?_⟩
  have a := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) pl.le) h 2
  rw [mul_pow,sq_abs] at a
  push_cast
  linarith only [a,s.scaleR,sq_nonneg (s.b:ℝ),
    mul_le_mul_of_nonneg_left Clock.logtwo.2 (sq_nonneg ((l:ℝ)*s.fixAt l y))]

theorem fix_effect (kl : s.k ≤ l) (hy : |s.long y| ≤ 10^10*s.b*l)
    (h : Typical (s.g.z + s.fixAt l y • tilt) (l^2) 100000 y z) :
    |s.price z - s.price y - (↑(l^2:ℕ):ℝ)*log 2| ≤ 10^9 ∧
    |s.long z| ≤ 10^9*l ∧ |s.short z-s.short y| ≤ 10^9*l := by
  obtain ⟨hl,hf,hs⟩ := fix_size kl hy
  have le : (s.k:ℝ) ≤ l := by exact_mod_cast kl
  have pl := s.kpos.trans_le le
  have pn : 1 ≤ l^2 := Nat.one_le_iff_ne_zero.mpr (by
    have h : 0 < l := Nat.cast_pos.mp pl
    positivity)
  have hp : 0 < log 2 := by linarith [Clock.logtwo.1]
  obtain ⟨a,b,c⟩ := h.tilted s.c pn (by norm_num) hf
  have e : √(↑(l^2:ℕ):ℝ) = l := by rw [Nat.cast_pow,sqrt_sq pl.le]
  rw [e] at a b c
  have eb : 2 * ((↑(l^2:ℕ):ℝ) * log 2) * s.fixAt l y = -s.long y := by
    rw [fixAt,mul_div_cancel₀ _ (by positivity : 2*((↑(l^2:ℕ):ℝ)*log 2) ≠ 0)]
  rw [eb] at b
  have eq : |s.fixAt l y| * l ≤ (s.k:ℝ) := by
    linarith only [hl,s.scaleR,s.b16,sq_nonneg ((s.b:ℝ)-1)]
  have ep : 0 ≤ (↑(l^2:ℕ):ℝ)*log 2*s.fixAt l y^2 := by positivity
  have pu : 0 ≤ prices s.g.z 0 := s.ppos
  unfold price long short at *
  refine ⟨?_,?_,?_⟩
  · linarith only [a,s.cheap,mul_le_mul_of_nonneg_left hs pu,mul_le_mul_of_nonneg_left eq pu]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp b,pl]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp c,pl,le,hs,ep]

end BorderRank.Tracking.Terrain
