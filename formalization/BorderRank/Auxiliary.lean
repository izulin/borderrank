import BorderRank.Separation

/-! Appendix A. The two auxiliary matrix products in one cyclic shift. -/
noncomputable section
namespace BorderRank.Tripod
open Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {h : Arms}

def logX (P : Tensor K) := logb 2 (Fintype.card P.shape.X)
def logY (P : Tensor K) := logb 2 (Fintype.card P.shape.Y)
def logZ (P : Tensor K) := logb 2 (Fintype.card P.shape.Z)
def gamma (h : Arms) (l : ℕ) := 1 / √(h.sigma*l)

structure Aux (s : Contact K h) (m l : ℕ) where
  plus : Tensor K
  minus : Tensor K
  left : ∃ f : Maps K (unitTensor K (2^(m*l))).shape plus.shape,
    f.act (unitTensor K (2^(m*l))).val = plus.val
  right : ∃ f : Maps K (unitTensor K (2^(m*l))).shape minus.shape,
    f.act (unitTensor K (2^(m*l))).val = minus.val
  pp : 0 < s.f plus
  pm : 0 < s.f minus
  cp : center h plus = s.f plus
  cm : center h minus = s.f minus
  price : 2*m*(l:ℝ)-0.0803*m < logb 2 (s.f plus) + logb 2 (s.f minus)
  mixed : h.X*logX plus + h.Y*logY minus + h.Z*logZ minus ≤ m*(l:ℝ) - 4*m/(5*gamma h l)

/-- Exact rank upper bound with padding. -/
def Exact (A : Tensor K) (r : ℕ) :=
  ∃ f : Maps K (unitTensor K r).shape A.shape, f.act (unitTensor K r).val = A.val

def rounded (m : ℕ) (a : ℝ) := ⌊bits (m*a)⌋₊

/-- The strict branch of the rectangular exponent upper
bound in the inverse shape coordinates of Appendix A. The theorem
`rectangular_exponent` derives it from the finite-size upper bound. -/
def Exponent (K : Type u) [Field K] : Prop :=
  ∀ x y z w : ℝ, 0 < x → 0 < y → 0 < z → x+y+z = 1 → 0 < w →
    ∀ l : ℕ, w < l → ∀ᶠ m : ℕ in atTop,
      Exact (mm K (rounded m (w*(1-x)*(1-z)))
        (rounded m (w*(1-x)*(1-y))) (rounded m (w*(1-y)*(1-z)))) (2^(m*l))

end BorderRank.Tripod
