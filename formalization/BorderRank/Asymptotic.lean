import BorderRank.Circuit
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Dual

/-! The ordinary rank underlying the exponential rate. The two input matrices
have sizes a by b and b by c. In Rectangle they are indexed by a,c,b. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank
open _root_.OAI.LinearAlgebra.MatrixExponent
open Real Filter
open scoped Classical Topology
universe u
variable {F : Type u} [Field F] {a b c : ℕ}

theorem exact_rank_eq (F : Type u) [Field F] (a b c : ℕ) :
    rank (mm F a b c) = Rectangle.rankW (Rectangle.ordinary F a c b) := by
  apply le_antisymm
  · obtain ⟨X,Y,Z,e⟩ := Rectangle.rankW_spec (Rectangle.ordinary F a c b)
    apply rank_le
    refine ⟨⟨fun x i => X i x, fun y i => Y i y, fun z i => Z i z⟩,?_⟩
    funext x y z
    rw [Maps.diagonal]
    simpa only [mul_assoc,Rectangle.ordinary] using e x y z
  · have u : Tripod.Exact (mm F a b c) (rank (mm F a b c)) := Nat.find_spec _
    obtain ⟨f,e⟩ := u
    refine Rectangle.rankW_le ⟨fun i x => f.x x i,fun i y => f.y y i,fun i z => f.z z i,?_⟩
    intro x y z
    have h := congrFun (congrFun (congrFun e x) y) z
    rw [Maps.diagonal] at h
    simpa only [mul_assoc,Rectangle.ordinary] using h

theorem rank_limit (F : Type u) [Field F] (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (rank (mm F (a^m) (b^m) (c^m)) : ℝ)^((m:ℝ)⁻¹)) atTop
      (𝓝 (exp (Rectangle.exponent F (log a) (log c) (log b)))) := by
  have h := Rectangle.asymptotic_converges (Rectangle.ordinary F a c b) ha hc hb
  rw [Rectangle.ordinary_rank F ha hc hb] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [exact_rank_eq,show Rectangle.WPower (Rectangle.ordinary F a c b) m =
    Rectangle.ordinary F (a^m) (c^m) (b^m) from Rectangle.WPower_one m]

end BorderRank
