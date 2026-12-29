import BorderRank.HeatPoint
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
def baseSum (I : Finset ℕ) (H T : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ I, (1/H i^2)*G (T i) r
def reserveSum (I : Finset ℕ) (H T : ℕ → ℝ) (b r : ℝ) :=
  ∑ i ∈ I, (1/H i^2)*(coeff b*E b (T i) r)
def score (I : Finset ℕ) (H T : ℕ → ℝ) (b r D : ℝ) :=
  (1-(reserveSum I H T b r+D)/baseSum I H T r)*(4/5)
def remaining (Λ : ℝ) (x : Position) (i : ℕ) := Λ-rate*i-depth x

def LocalStep : Prop :=
  ∀ (s : Scale) (b Λ α D h ε : ℝ) (x : Position) (I : Finset ℕ) (H : ℕ → ℝ),
    let y := offset α x
    let r := radius y
    let T := remaining Λ x
    0 < D → I.Nonempty → (∀ i ∈ I, 1 ≤ H i) →
    (∀ i ∈ I, Window s b (T i) r) → (∀ i ∈ I, 2*b ≤ T i) →
    s.p 740 ≤ h → h ≤ s.p 750 → 0 ≤ ε → (∀ i ∈ I, ε ≤ (T i)⁻¹) →
    0 < score I H T b r D →
    ∃ d : Triple, total d = 0 ∧ ‖d‖ ≤ 1/12 ∧
      ∀ (μ : Law Position), Estimates phaseK h ε d x μ →
      ∀ F : Position → ℝ, (∀ z, 0 ≤ F z) →
        (∀ z, (∀ i ∈ I, b ≤ remaining Λ z i) →
          score I H (remaining Λ z) b (radius (offset α z)) (D*exp (-2*stepPrice h x z)) ≤ F z) →
        score I H T b r D ≤ μ.expect F

def Reserve : Prop :=
  ∀ {b T r : ℝ}, 1 ≤ b → b ≤ T → 0 ≤ r →
    -(G T r)/10 + coeff b*decay T*H T r/2 ≤ coeff b*E b T r
end BorderRank.Tripod.Capped.Heat
