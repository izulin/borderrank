import BorderRank.TripodAtlas
import BorderRank.PreSpectrum

/-! # Sending a tensor from the center

Apply the source estimate to an identity map at the midpoint of
each arm. There are no shared inputs to pay for, so closing the array
recovers the original tensor at the tips. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank
open Real Tripod Tripod.Cycle Finset
universe u
variable {K : Type u} [Field K] {h : Arms}

/-- Prices on the three families of pairwise shared indices. -/
structure Wires (h : Arms) (s : Spectrum K) : Prop where
  xy : ∀ n, s.f (mm K 1 n 1) = (n:ℝ)^(h.X+h.Y)
  yz : ∀ n, s.f (mm K 1 1 n) = (n:ℝ)^(h.Y+h.Z)
  xz : ∀ n, s.f (mm K n 1 1) = (n:ℝ)^(h.X+h.Z)

namespace Tripod.Cycle.RawAtlas
variable {s : Spectrum K} (A : RawAtlas s h)

def identity (T : Tensor K) : Maps K (batch (2^0) T).shape T.shape :=
  ⟨fun i a => point i a.2,fun j b => point j b.2,fun k c => point k c.2⟩

theorem identity_close (T : Tensor K) : Cycle.close (single (L:=0) T (identity T)) = T := by
  refine congrArg (Tensor.mk T.shape) ?_
  funext i j k
  change (∑ _ : Labels (fun _ : Unit => 0), ∑ a, point i a * ∑ b, point j b *
    ∑ c, point k c * T.val a b c) = _
  have hc : Fintype.card (Labels (fun _ : Unit => 0)) = 1 := by
    rw [Fintype.card_congr (Equiv.funUnique _ _)]
    simp
  rw [sum_const,card_univ,hc,one_smul]
  exact (point_sum i _).trans ((point_sum j _).trans (point_sum k _))

theorem center_positive {T : Tensor K} (h : Arms) (p : 0 < s.f T) : 0 < center h T := by
  have ne : ∃ i j k, T.val i j k ≠ 0 := by
    by_contra! eq
    have he : T = ⟨T.shape,0⟩ := congrArg (Tensor.mk T.shape) (funext fun i =>
      funext fun j => funext (eq i j))
    exact p.ne' ((congrArg s.f he).trans (s.zero T.shape))
  obtain ⟨i,j,k,_⟩ := ne
  have a : 0 < Fintype.card T.shape.X := Fintype.card_pos_iff.mpr ⟨i⟩
  have b : 0 < Fintype.card T.shape.Y := Fintype.card_pos_iff.mpr ⟨j⟩
  have c : 0 < Fintype.card T.shape.Z := Fintype.card_pos_iff.mpr ⟨k⟩
  unfold center
  positivity

include A in
theorem bound (T : Tensor K) : s.f T ≤ center h T := by
  by_cases p : 0 < s.f T
  · let x : Unit → ℝ := fun _ => 1/2
    have ix : Inside x := by intro;norm_num [x]
    have cost := A.source (L:=0) T (identity T) x ix
    have pay := A.close (single (L:=0) T (identity T)) x ix
    rw [identity_close] at pay
    have lo : logb 2 (max 1 (s.f T)) ≤ logb 2 (center h T) := by
      simp only [affine,Fintype.sum_unique,Nat.cast_zero,zero_mul,add_zero] at pay
      change _ ≤ 1/2*logb 2 (max 1 (s.f T))+(1-1/2)*logb 2 (center h T) at cost
      linarith only [pay,cost]
    exact (le_max_right 1 _).trans ((Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (by positivity) (center_positive h p)).mp lo)
  exact (le_of_not_gt p).trans (by unfold center;positivity)

def contact (w : Wires h s) : Contact K h where
  toSpectrum := s
  bound := A.bound
  xy := w.xy
  yz := w.yz
  xz := w.xz

def atlas (w : Wires h s) : Atlas (A.contact w) := ⟨A⟩

end Tripod.Cycle.RawAtlas
end BorderRank
