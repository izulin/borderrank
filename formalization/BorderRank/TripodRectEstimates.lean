import BorderRank.SteeringMartingaleShapeCuts
import BorderRank.TripodPlay

/-! Rectangular phase estimates in the original zero-sum coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Steering GoodPath

def stepShape (z : Triple) (x y : Position) : Triple :=
  coordinate z y - coordinate z x

def stepPrice (z : Triple) (h : ℝ) (x y : Position) : ℝ :=
  dot (prices z) (y.gain-x.gain) - h

def arm (z : Triple) : Triple := fun i => (prices z (i+1)+prices z (i+2)-prices z i)/2

def phaseK (c : ℝ) : ℝ := 10^23 * (1/c^2)^2

structure Estimates (z : Triple) (K h ε : ℝ) (d : Triple) (x : Position)
    (μ : Law Position) : Prop where
  path : μ.All (fun y => ‖stepShape z x y‖ ≤ K*h ∧ |stepPrice z h x y| ≤ K*h)
  mean (i : Fin 3) :
    |μ.expect (fun y => stepShape z x y i) - 2*h*d i| ≤ K*(‖d‖+h*‖d‖^2+ε)
  cross (i j : Fin 3) :
    |μ.expect (fun y => stepShape z x y i * stepShape z x y j) -
      ((if i=j then 2*z i else 0)-2*z i*z j)*h| ≤ K*(√h+h^2*‖d‖+h^2*ε)
  price : |μ.expect (stepPrice z h x) + 4*h*dot (arm z*d) d| ≤ K*(‖d‖^2+ε)
  square : μ.expect (fun y => (stepPrice z h x y + 4*dot (arm z*d) (stepShape z x y))^2) ≤
    K*(‖d‖^2+h^2*‖d‖^4+ε)

theorem phaseK_ge (g : Shape.Direction) : 1 ≤ phaseK g.c := by
  have hp := g.pos
  have h : 1 ≤ 1/g.c^2 := (one_le_div (by positivity)).mpr (pow_le_one₀ hp.le g.c_le)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

end BorderRank.Tripod.Capped.Rect
