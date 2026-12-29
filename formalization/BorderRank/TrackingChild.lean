import BorderRank.TrackingCorrection

/-! At a test the duration of the correction is fixed. The interval
of useful translations can move but remains inside the earlier one. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Terrain.Safe
open Real Steering Finset
variable {d j l n i : ℕ} {x y z : Position} {s : Terrain}

theorem child (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l) (hi : i < s.b)
    (h : Typical s.g.z (s.testAt j l n x i) 100000 x y)
    (u : Typical (s.g.z + s.fixAt l y • tilt) (l^2) 100000 y z) :
    s.Safe (d+1) (s.start j l i) l (n+s.testAt j l n x i+l^2) z ∧
    s.zone (s.start j l i) l z ⊆ s.zone j (s.b*l) x ∧
    ∀ t ∈ s.zone (s.start j l i) l z, s.detects (s.start j l i) l t y := by
  obtain ⟨a,b,c⟩ := wait_bounds w kl hi.le h
  obtain ⟨ap,bp,cp⟩ := fix_effect kl b u
  have le : (s.k:ℝ) ≤ l := by exact_mod_cast kl
  have pl := s.kpos.trans_le le
  have d₀ : 0 ≤ s.width j - s.width (s.start j l i) ∧
      s.width j - s.width (s.start j l i) ≤ 2*s.b*l := by
    have e := w.step_width (Nat.zero_le _) hi.le
    rw [show s.start j l 0 = j by simp [start],Nat.cast_zero,sub_zero] at e
    exact ⟨(mul_nonneg (mul_nonneg s.slope.1.le (Nat.cast_nonneg _)) pl.le).trans e.1,
      e.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le)
        (by norm_num)) pl.le)⟩
  have ll : 16*(l:ℝ) ≤ s.b*l := mul_le_mul_of_nonneg_right s.b16 pl.le
  have e : |s.center (s.start j l i) z - s.center j x| ≤ 10^10*s.b*l := by
    unfold center
    rw [abs_le]
    constructor <;>linarith only [abs_le.mp c,abs_le.mp cp,ll,d₀,pl]
  have w₁ := w.room hi.le
  have small : s.p*(10^10*s.b*l) ≤ (l:ℝ)^2/10 := by
    have bl : 10^11*(s.b:ℝ) ≤ l := by
      linarith only [s.scaleR,s.b16,le,sq_nonneg ((s.b:ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_right bl pl.le,
      mul_le_mul_of_nonneg_right s.pSmall (show 0 ≤ (s.b:ℝ)*l by positivity)]
  have w₂ : |s.p * (s.center (s.start j l i) z - s.center j x)| ≤ (l:ℝ)^2/10 := by
    rw [abs_mul,abs_of_nonneg s.ppos]
    exact (mul_le_mul_of_nonneg_left e s.ppos).trans small
  have low : 100 ≤ (l:ℝ)^2 := by nlinarith only [le,s.kBig,sq_nonneg ((l:ℝ)-1)]
  have pp := w.drift
  refine ⟨⟨kl,w.space_child hi,w.rest kl hi.le,?_,bp,?_,?_⟩,?_,?_⟩
  · rw [abs_le]
    push_cast at ap ⊢
    constructor <;> linarith only [abs_le.mp pp,abs_le.mp a,abs_le.mp ap]
  · unfold due at w₁ ⊢
    push_cast at w₁ ⊢
    linarith only [w₁,abs_le.mp w₂,low,mul_le_mul_of_nonneg_left Clock.logtwo.2 (sq_nonneg (l:ℝ))]
  · unfold due at w₁ ⊢
    push_cast at w₁ ⊢
    linarith only [w₁,abs_le.mp w₂,low,mul_le_mul_of_nonneg_left Clock.logtwo.1 (sq_nonneg (l:ℝ))]
  · intro t ht
    rw [zone,s.mem_grid,abs_le] at ht ⊢
    push_cast
    constructor <;>linarith only [ll,ht,abs_le.mp e,pl]
  intro t ht
  rw [zone,s.mem_grid,abs_le] at ht
  rw [detects,abs_le]
  unfold toll center at *
  constructor <;>linarith only [ht,abs_le.mp cp,pl]

end BorderRank.Tracking.Terrain.Safe
