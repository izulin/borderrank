import BorderRank.SteeringMartingaleFavorable
import BorderRank.SteeringMove
import BorderRank.SteeringLoss

/-! # Length profiles in an adaptive phase -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath

/-- Exact length of each halving, along with the next polynomial sizes. -/
inductive Lengths (δ : ℕ → ℝ) (d k : ℕ) : ℕ → ℕ → Lists → Sizes → Sizes → Prop where
  | nil (j u : ℕ) (a : Sizes) : Lengths δ d k j u [] a a
  | cons {j u : ℕ} {l : Targets.Plan} {as : Lists} {a b c : Sizes}
    (step : δ j = 1/(Clock.R k:ℝ)^13)
    (h : l.length = Clock.mesh (min (d+j) (Clock.R k)))
    (hb : ∀ i, 0 < b i) (sum : size b = Clock.M k u)
    (diff : ∀ i, a i = b i + l.count i * Clock.unit k (u+1) (min (d+j) (Clock.R k)))
    (tail : Lengths δ d k (j+1) u as b c) :
    Lengths δ d k j (u+1) (Targets.halving l::as) a c

end BorderRank.Steering.GoodPath
