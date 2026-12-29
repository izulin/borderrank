import BorderRank.ShapeTerminal
import BorderRank.SteeringShapeDeliver

/-! Fixed directions, uniformly in their least allowed mass. -/
noncomputable section
namespace BorderRank.Steering
open Real GoodPath.Shape Tripod
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem direction_upper (c : ℝ) :
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ {F : Type u} [Field F] [Infinite F], ∀ g : Direction, g.c = c →
        ∀ W : ℝ, M ≤ W →
        (br (mm F (length g W 1) (length g W 2) (length g W 0)):ℝ) ≤ C*exp W*√W := by
  let k := Direction.k' c
  let d := max (Direction.d' c) ⌈Frame.cost (Move.rate (c/8)/2)⌉₊
  let B := Direction.B' c
  let R := Clock.R k
  let s := (R:ℝ)*log 2
  let r := ⌈B+48+12*pBound c⌉₊
  let b := Frame.stock (r+8)*(⌊exp d⌋₊*(2*(1+2)))^3
  let m := (r:ℝ)*R + ceiling + log 4 + 30*log R-d
  have hk : 200 ≤ k := le_max_left _ _
  have hs : 1 ≤ s := by
    unfold s R
    linarith [GoodPath.R_lower hk,mul_le_mul_of_nonneg_left Clock.logtwo.1
      (Nat.cast_nonneg (Clock.R k))]
  refine ⟨1+2*b*(squarePadding m s:ℝ)^4,2*s,by positivity,by linarith,?_⟩
  intro F _ _ g eq W hw
  have hp : 1 ≤ W := by linarith
  have hn : 2*Clock.R k ≤ steps W := by
    have a := hw.trans (steps_estimate hp hs).1
    unfold s R at a
    rw [← mul_assoc] at a
    have := (mul_le_mul_iff_left₀ (log_pos (by norm_num : (1:ℝ)<2))).mp a
    exact_mod_cast this
  have q : g.dmin ≤ d := by rw [Direction.dmin,eq];exact le_max_left _ _
  have h : Frame.cost g.κ ≤ (d:ℝ) := by
    rw [Direction.κ,eq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨a,w,o,H,K,hh,hK,hv,ha,hx,hf⟩ := Frame.Shape.deliver F g (steps W) k d B hn hk
    (by rw [Direction.kmin,eq]) (g.dmin_ge.trans q) q h (by rw [Direction.Bmin,eq])
  have h' := rect_terminal g hp hs hh hK hv ha hx (ofThin_ranked hf)
  have rm : Frame.Shape.margin g k d B = m := by
    unfold Frame.Shape.margin Frame.Shape.radius;rw [eq]
  have rb : Frame.Shape.budget g B d = b := by
    unfold Frame.Shape.budget Frame.Shape.radius;rw [eq]
  rw [rm,rb] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (exp_pos _).le) (sqrt_nonneg _))

theorem strict_upper (A : ℝ) (ha : 1 ≤ A) :
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ {F : Type u} [Field F] [Infinite F], ∀ x y z : ℝ, 0 < z → z ≤ x → z ≤ y →
        x ≤ A*z → y ≤ A*z → x*y ≤ z*(x+y) → M ≤ curve x y z →
        (br (mm F ⌈exp x⌉₊ ⌈exp y⌉₊ ⌈exp z⌉₊):ℝ) ≤
          C*exp (curve x y z)*√(curve x y z) := by
  obtain ⟨C,M,hc,hm,t⟩ := direction_upper.{u} (1/(9*A))
  refine ⟨C,M,hc,hm,?_⟩
  intro F _ _ x y z hz zx zy a b h m
  obtain ⟨g,e,p,q,r⟩ := rectangle_bounded hz zx zy h ha a b
  have v := t (F := F) g e _ m
  have hp : curve x y z ≠ 0 := (zero_lt_one.trans_le (hm.trans m)).ne'
  simpa only [length,p,q,r,div_mul_cancel₀ _ hp] using v

end BorderRank.Steering
