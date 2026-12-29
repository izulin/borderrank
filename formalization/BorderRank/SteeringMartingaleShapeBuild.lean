import BorderRank.SteeringMartingaleShapeProfiles

/-! # Interface between adaptive phase schedules and the polynomial construction -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock

structure Build (g : Direction) {n k₀ : ℕ} (p : Route n k₀) (S : Schedule) (d : ℕ) (B a δ : ℝ) where
  start : ℕ → Sizes
  exit : ℕ → Sizes
  kernel : S.K = roundedKernel p.delta
  first : S.first = p.first
  seed : S.d = d
  rate : S.κ = g.κ
  accept : S.accept = check g.z p.r B a δ
  narrow : ∀ j ≤ p.N, Narrow g (p.k j) (p.u j) (start j)
  wide : ∀ j < p.N, Narrow g (p.k j) (p.u (j+1)) (exit j)
  same : ∀ j < p.N, p.k (j+1) = p.k j → exit j = start (j+1)
  reset : ∀ j < p.N, p.k (j+1) ≠ p.k j → Fresh g (p.k j) (p.u (j+1)) (exit j)
  lengths : ∀ j < p.N, ∀ x, S.accept j x →
    Lengths p.delta d (p.k j) (p.first j) (p.u j) (S.plan j x) (start j) (exit j)
  count : ∀ j < p.N, ∀ x, S.accept j x → (S.plan j x).length = p.u j - p.u (j+1)
  planned : ∀ j < p.N, ∀ x, S.accept j x →
    Planned S p.delta p.r (p.eps d) (p.loss d) g.z g.c j x

end BorderRank.Steering.GoodPath.Shape
