import BorderRank.Heat

/-! Interface between the scalar heat estimate and the finite play.
All tests are on finite binary laws, including the price martingale. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath
set_option autoImplicit false

def depth (x : Position) := dot (prices thirds) x.gain
def offset (α : ℝ) (x : Position) : Triple :=
  fun k => coordinate thirds x k - 3/2*(if k=0 then -2*α else α)

def Strategy (B₀ C : ℝ) : Prop :=
  ∀ (J M R : ℕ) (S : Finset ℕ) (H : ℕ → ℝ) (d Λ α : ℝ) (o : Fin 3),
    1 ≤ d → 100*B₀*d^2 ≤ M → Λ = 8*M+rate*J →
    S ⊆ Ico J (J+M) → (∀ i ∈ S, R ≤ i) →
    (∀ i ∈ S, 1 ≤ H i) →
    1 ≤ (∑ i ∈ S, 1/H i^2) →
    (∀ i ∈ S, near S (d^2) (fun j => 1/H j^2) i ≤ 8*logarithm (d^2) M*(1/H i^2)) →
    0 ≤ α → α ≤ √(M:ℝ) →
    ∃ F : ℝ → Position → ℝ, 1/2 ≤ F 0 ⟨o,0⟩ ∧
      (∀ u x, F u x ≤ 1) ∧
      ∀ (u : ℝ) (x : Position), 0 ≤ u → 0 < F u x →
        (∃ i ∈ S, B₀*d^2 ≤ Λ-rate*i-depth x ∧ Λ-rate*i-depth x ≤ 2*B₀*d^2 ∧
          ‖offset α x‖ ≤ C*d ∧
          H i * √((∑ j ∈ S, 1/H j^2)/(M*logarithm (d^2) M)) ≤ C*exp (depth x-u)) ∨
        (∃ (n : ℕ) (b : Triple), 2 ≤ n ∧ n ≤ M ∧ u+2*n ≤ Λ-rate*R+C*log M ∧
          total b = 0 ∧ ‖b‖ ≤ 1/12 ∧
          ∀ (ε : ℝ) (μ : Law Position), 0 ≤ ε → ε ≤ 1/(M:ℝ)^10 →
            Estimates phaseK (n*log 2) ε b x μ →
            F u x ≤ μ.expect (F (u+n*log 2)))

end BorderRank.Tripod.Capped
