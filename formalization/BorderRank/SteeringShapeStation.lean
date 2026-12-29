import BorderRank.SteeringShapePlan

/-! Nonuniform side lengths at a fixed terminal scale. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border GoodPath GoodPath.Shape
universe u
variable {g : Direction} {S : Schedule} {n k₀ d : ℕ}
    {B a δ : ℝ} {p : Clock.Route n k₀}

theorem from_paths (F : Type u) [Field F] [Infinite F]
    (b : GoodPath.Shape.Build g p S d B a δ)
    (hn : 2*Clock.R k₀ ≤ n) (hk : 200 ≤ k₀) (hd : 10 ≤ d) (ht : Frame.cost g.κ ≤ d)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (first : 2*Clock.R (p.k 0) ≤ n) (more : 0 < p.N)
    (success : ∀ x : Position, (∀ i, x.gain i = 0) → 1/4 ≤ value S p.N 0 x) :
    ∃ a w o H K, 4 ≤ H ∧ H ≤ K ∧ (∀ i, H^2 ≤ w i) ∧ (∀ i, 1 ≤ a i) ∧
      (∀ i, ∃ x : ℝ, side g.z i*Phase.paid (n*log 2) (Clock.R k₀*log 2) - margin g k₀ d B ≤ x ∧
        ⌊exp x⌋₊ ≤ w i) ∧ Ranked (budget g B d*2^n) (station F a w o H K) := by
  let G : Goal F := ⟨radius g B+8,meets F
    (fun i => side g.z i*Phase.paid (n*log 2) (Clock.R k₀*log 2)-margin g k₀ d B)⟩
  have t : Test S.κ d := by rw [b.rate]; exact ⟨g.κ_pos,hd,ht⟩
  suffices ∃ T, G.ok T ∧ Ranked (budget g B d*2^n) T by
    obtain ⟨T,⟨a,w,o,H,K,h₁,h₂,h₃,h₄,h₅,rfl⟩,rank⟩ := this
    exact ⟨a,w,o,H,K,h₁,h₂,h₃,h₄,h₅,rank⟩
  apply ship (G:=G) (plan b hk ha hδ) hk t rfl first more
    (b.narrow _ (Nat.zero_le _)).1.size_eq success
  intro A h
  have r : 32 ≤ Clock.R (p.k p.N) := by rw [p.endStage];have := Clock.large hk;omega
  have j : Clock.R (p.k p.N) ≤ d+p.first p.N := by
    rw [p.endStage,Clock.Route.first,p.stop];omega
  apply terminal t r j h (b.narrow _ le_rfl).1.1 rfl
  intro x hx
  obtain ⟨acc,wire⟩ := required_in (plan b hk ha hδ) (Nat.add_zero p.N) x hx
  refine ⟨wire,?_⟩
  intro i
  rw [b.accept] at acc
  have z := (abs_le.mp (window p hk ha hδ le_rfl acc i)).1
  rw [p.stop,p.endStage] at z
  rw [p.endStage]
  unfold margin
  linarith

end BorderRank.Steering.Frame.Shape
