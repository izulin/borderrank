import BorderRank.SteeringMartingaleProfiles

/-! Moment bounds used by the square stopping rule. The coordinate is
the unwhitened zero-sum triple. In these coordinates the covariance
is two thirds of the orthogonal projection onto the zero-sum plane. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Steering GoodPath

def stepShape (x y : Position) : Triple := coordinate thirds y - coordinate thirds x

def stepPrice (h : ℝ) (x y : Position) : ℝ :=
  dot (prices thirds) (y.gain-x.gain) - h

structure Estimates (K h ε : ℝ) (d : Triple) (x : Position) (μ : Law Position) : Prop where
  path : μ.All (fun y => ‖stepShape x y‖ ≤ K*h ∧ |stepPrice h x y| ≤ K*h)
  mean (i : Fin 3) :
    |μ.expect (fun y => stepShape x y i) - 2*h*d i| ≤ K*(‖d‖+h*‖d‖^2+ε)
  cross (i j : Fin 3) :
    |μ.expect (fun y => stepShape x y i * stepShape x y j) -
      ((if i=j then 2/3 else 0)-2/9)*h| ≤ K*(√h+h^2*‖d‖+h^2*ε)
  price : |μ.expect (stepPrice h x) + 3/2*h*dot d d| ≤ K*(‖d‖^2+ε)
  square : μ.expect (fun y => (stepPrice h x y + 3/2*dot d (stepShape x y))^2) ≤
    K*(‖d‖^2+h^2*‖d‖^4+ε)

def phaseK : ℝ := 10^20

theorem phaseK_ge : 1 ≤ phaseK := by norm_num [phaseK]

end BorderRank.Tripod.Capped
