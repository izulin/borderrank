import BorderRank.NetThreshold

/-! Threshold control from the prices of independent labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Real Tripod Tripod.Moving Finset
open scoped Classical
variable {K : Type} [Field K] {h : Arms}

theorem control (U : Prices.Atlas K Twig) (s : Contact K h)
    (match' : ∀ T, logb 2 (max 1 (s.f T)) = U.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T))
    (cost : ∀ {S : Type} [Fintype S] [DecidableEq S] (R : ℕ), 0 < R →
      ∀ (x : S → Fin 3 → ℝ), (∀ i, Minimum.Positive (x i)) →
      (Bus.source h x R).cost U (Bus.diag K) ≤
        ∑ i, G (x i 0) (x i 1) (x i 2)*logb 2 R) : Control s := by
  intro I J R S _ _ MX MY MZ _ _ _ x y z a b c u v w X Y Z _ pr pa ha pb hb pc hc hx hy hz
  let T : Tensor K := ⟨I,fun i j k => ∑ q, ∑ t, X q t i * Y q t j * Z q t k⟩
  have e := Bus.contract (I:=I) U h pa ha pb hb pc hc hx hy hz
  have f := cost R pr (Bus.lengths h x y z a b c) (Bus.positive h pa pb pc)
  rw [← sum_mul] at f
  refine (le_max_right 1 (s.f T)).trans ?_
  apply (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (s.f T)))).mp
  have p : 0 < log 2 := log_pos (by norm_num)
  have eq : log (max 1 (s.f T)) = U.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T) * log 2 :=
    (div_eq_iff p.ne').mp (match' T)
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_right
    (e.trans (add_le_add f le_rfl)) p.le)
  simp only [add_mul,mul_assoc,Real.logb,div_mul_cancel₀ _ p.ne']
  simp only [← add_assoc]
  exact le_refl _

end BorderRank.Net
