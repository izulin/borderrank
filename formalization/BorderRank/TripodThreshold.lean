import BorderRank.Rectangle

/-! The numerical data required by the threshold construction. The
variable B counts blocks and D counts marked positions within the B
selected coordinates. All the logarithms here are natural. -/

set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Moving
open Real
universe u
variable {K : Type u} [Field K] {h : Arms}

structure Plan (s : Contact K h) (T : Tensor K) (R : ℕ) (v : ℝ) where
  Q : ℕ
  B : ℕ
  J : ℕ
  D : ℕ
  pq : 0 < Q
  pj : 0 < J
  pb : 0 < B
  dm : D ≤ B
  agreement : (J:ℝ)^2 * (1+1/(Q:ℝ))^B ≤ (2:ℝ)^D
  P : Tensor K
  exactP : Exact P (R^B)
  pp : 0 < s.f P
  a : ℝ
  pa : 0 < a
  ale : a ≤ 1
  low : (B:ℝ)*Q*v + (h.Y+h.Z)*log J + log 2 ≤
    log J + ((B:ℝ)*Q-B)*log (s.f T) + log (s.f P)
  high : (1+a*h.X+h.Y+h.Z)*log J +
    D * G (h.X*a) h.Y h.Z * log R +
    ((B:ℝ)-D)*a*log R + ((B:ℝ)*Q-B)*log R +
    (1-a)*h.X*log (Fintype.card P.shape.X) +
    (1-a)*((B:ℝ)-D)*(h.Y*log (Fintype.card T.shape.Y)+h.Z*log (Fintype.card T.shape.Z)) ≤
    (B:ℝ)*Q*log R

end BorderRank.Tripod.Moving
