import BorderRank.TripodRectGame

/-! Interface between the scalar heat estimate and the finite play.
All tests are on finite binary laws, including the price martingale. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Finset Real Steering GoodPath
set_option autoImplicit false

def Policy (B₀ C w U : ℝ) (g : Shape.Direction) : Prop :=
  ∀ (J M R : ℕ) (S : Finset ℕ) (H : ℕ → ℝ) (d Λ α : ℝ) (o : Fin 3),
    1 ≤ d → 100*B₀*d^2 ≤ M → Λ = (8+w)*M+w*J →
    S ⊆ Ico J (J+M) → (∀ i ∈ S, R ≤ i) →
    (∀ i ∈ S, 1 ≤ H i) →
    1 ≤ (∑ i ∈ S, 1/H i^2) →
    (∀ i ∈ S, near S (d^2) (fun j => 1/H j^2) i ≤ 8*logarithm (d^2) M*(1/H i^2)) →
    0 ≤ α → α ≤ √(M:ℝ) →
    ∃ F : ℝ → Position → ℝ, 1/2 ≤ F 0 ⟨o,0⟩ ∧
      (∀ u x, F u x ≤ 1) ∧
      ∀ (u : ℝ) (x : Position), 0 ≤ u → 0 < F u x →
        ((∃ i ∈ S, B₀*d^2 ≤ Λ-w*i-depth g.z x ∧ Λ-w*i-depth g.z x ≤ 2*B₀*d^2 ∧
          ‖offset g.z α x‖ ≤ C*d ∧
          H i * √((∑ j ∈ S, 1/H j^2)/(M*logarithm (d^2) M)) ≤ C*exp (depth g.z x-u)) ∨
         (∃ i ∈ S, let T := Λ-w*i-depth g.z x
                    let r := ‖offset g.z α x‖
                    U*(1+r) ≤ T ∧ d^2 ≤ T ∧
                    exp (U*(1+log (T/d^2)+r^2/T))*H i *
                      √((∑ j ∈ S, 1/H j^2)/(M*logarithm (d^2) M)) ≤ exp (depth g.z x-u))) ∨
        (∃ (n : ℕ) (b : Triple), 2 ≤ n ∧ n ≤ M ∧ u+2*n ≤ Λ-w*R+C*log M ∧
          total b = 0 ∧ ‖b‖ ≤ g.c ∧
          ∀ (ε : ℝ) (μ : Law Position), 0 ≤ ε → ε ≤ 1/(M:ℝ)^10 →
            Estimates g.z (phaseK g.c) (n*log 2) ε b x μ →
            μ.All (fun z => depth g.z x ≤ depth g.z z) →
            F u x ≤ μ.expect (F (u+n*log 2)))

def Policies : Prop :=
  ∀ L U : ℝ, 1 ≤ L → 1 ≤ U → ∃ B₀ C : ℝ, 4 ≤ B₀ ∧ 1 ≤ C ∧
    ∀ (w : ℝ) (g : Shape.Direction), 1 ≤ L*w → w ≤ L → 1 ≤ L*g.c → Policy B₀ C w U g

end BorderRank.Tripod.Capped.Rect
