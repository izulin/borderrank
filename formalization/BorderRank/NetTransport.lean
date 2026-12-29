import BorderRank.NetCost

/-! Moving coordinates one at a time has a dimension-times-distance cost. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Net.Chart
open OAI.LinearAlgebra.MatrixExponent Real Finset
open scoped Classical
variable {P K α β : Type} [Field K] [PseudoMetricSpace P]

def move (A : Chart P α) (v : A.I → P) : Chart P α := { A with pos := v }

def freight (A : Chart P α) (v : A.I → P) :=
  ∑ i, dist (A.pos i) (v i) * logb 2 (Fintype.card (A.leg i))

theorem transport (A : Chart P α) (a : Prices.Atlas K P) (f : α → K) (v : A.I → P) :
    (A.move v).cost a f ≤ A.cost a f +
      ∑ i, dist (A.pos i) (v i) * logb 2 (Fintype.card (A.leg i)) := by
  have e := a.move_cost (A.repr f) A.pos v
  change |A.cost a f - (A.move v).cost a f| ≤ A.freight v at e
  change _ ≤ _ + A.freight v
  linarith only [(abs_le.mp e).1]

theorem freight_stay (A : Chart P α) : A.freight A.pos = 0 := by
  simp [freight]

theorem freight_join (A : Chart P α) (B : Chart P β) (v : A.I → P) (w : B.I → P) :
    (A.join B).freight (Sum.elim v w) = A.freight v+B.freight w := by
  unfold freight
  exact Fintype.sum_sum_type _

end BorderRank.Net.Chart
