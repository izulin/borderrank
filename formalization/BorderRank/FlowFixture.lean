import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import BorderRank.FlowPolicy
import BorderRank.TripodHeatStop
import BorderRank.HeatReserve

/-! Global parameters for the rectangular heat policy. The parameter W
controls all fixed costs before the final discharge. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

structure Constants where
  L : ℝ
  U : ℝ
  W : ℝ
  B₀ : ℝ
  C : ℝ
  lge : 1 ≤ L
  uge : 1 ≤ U
  large : 10^40 ≤ W
  expCost : exp (100*L) ≤ W
  emergency : U ≤ W
  base : W ≤ B₀
  root : 10^6*W ≤ B₀^(1/6400:ℝ)
  cost : 10^50*W*(1+log (2*B₀))*B₀ ≤ C
  price : exp (10^50*W*(1+log (2*B₀))) ≤ C

namespace Constants
variable (k : Constants)
theorem one : 1 ≤ k.W := by linarith [k.large]
theorem wp : 0 < k.W := zero_lt_one.trans_le k.one
theorem bp : 1 ≤ k.B₀ := k.one.trans k.base
theorem span : 100*k.L ≤ k.W := by linarith [k.expCost,add_one_le_exp (100*k.L)]
theorem cap : 10^50*k.W*(1+log (2*k.B₀)) ≤ k.C :=
  (le_mul_of_one_le_right (by have := k.wp;have := log_nonneg (by linarith [k.bp] : 1 ≤ 2*k.B₀)
                              positivity) k.bp).trans k.cost
theorem cg : 10^50*k.W ≤ k.C :=
  (le_mul_of_one_le_right (by have := k.wp; positivity)
    (le_add_of_nonneg_right (log_nonneg (by linarith [k.bp])))).trans k.cap
theorem cl : 1 ≤ k.C := by linarith [k.cg,k.one]

theorem choose (L U : ℝ) (h : 1 ≤ L) (e : 1 ≤ U) :
    ∃ k : Constants, k.L=L ∧ k.U=U := by
  let W := 10^40+exp (100*L)+U
  obtain ⟨B,hb,hh⟩ := ((Filter.eventually_ge_atTop W).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6400)).eventually
      (Filter.eventually_ge_atTop (10^6*W)))).exists
  let A := 10^50*W*(1+log (2*B))
  exact ⟨⟨L,U,W,B,max (A*B) (exp A),h,e,by unfold W;linarith [exp_pos (100*L)],
    by unfold W;linarith,by unfold W;linarith [exp_pos (100*L)],hb,hh,
    le_max_left _ _,le_max_right _ _⟩,rfl,rfl⟩
end Constants

structure Board extends Constants where
  w : ℝ
  g : Shape.Direction
  J : ℕ
  M : ℕ
  R : ℕ
  S : Finset ℕ
  f : ℕ → ℝ
  d : ℝ
  Λ : ℝ
  α : ℝ
  pace : 1 ≤ L*w
  limit : w ≤ L
  interior : 1 ≤ L*g.c
  unit : 1 ≤ d
  many : 100*B₀*d^2 ≤ M
  level : Λ = (8+w)*M+w*J
  sub : S ⊆ Ico J (J+M)
  cut : ∀ i ∈ S, R ≤ i
  fees : ∀ i ∈ S, 1 ≤ f i
  weight : 1 ≤ (∑ i ∈ S, 1/f i^2)
  sparse : ∀ i ∈ S, near S (d^2) (fun j => 1/f j^2) i ≤ 8*logarithm (d^2) M*(1/f i^2)
  low : 0 ≤ α
  high : α ≤ √(M:ℝ)

namespace Board
variable (g : Board) {i : ℕ}
def b := g.B₀*g.d^2
def sumW := ∑ i ∈ g.S, 1/g.f i^2
def due (i : ℕ) := g.Λ-g.w*i
def fee (i : ℕ) := 1/g.f i^2/g.M
def normalization := log ((g.M:ℝ)^2/g.sumW)/2 + 10^5*g.W

theorem sp : g.S.Nonempty := by
  by_contra e
  have h := g.weight
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at h
  linarith
theorem dp : 0 < g.d := zero_lt_one.trans_le g.unit
theorem ss : 0 < g.sumW := zero_lt_one.trans_le g.weight
theorem margin : 100*g.b ≤ g.M := by unfold b;linarith only [g.many]
theorem b_le : g.B₀ ≤ g.b := le_mul_of_one_le_right (by linarith [g.bp]) (one_le_pow₀ g.unit)
theorem bg : 1 ≤ g.b := g.bp.trans g.b_le
theorem big : 10^40 ≤ g.b := g.large.trans (g.base.trans g.b_le)
theorem ml : 1 ≤ (g.M:ℝ) := by linarith [g.margin,g.bg]
theorem mp : 0 < (g.M:ℝ) := zero_lt_one.trans_le g.ml
theorem drift : 0 < g.w := pos_of_mul_pos_right (by linarith [g.pace] : 0 < g.L*g.w)
  (by linarith [g.lge])
theorem fee_pos (hi : i ∈ g.S) : 0 < g.fee i := by
  have := g.fees i hi
  have := g.mp
  unfold fee
  positivity
theorem bounded : g.sumW ≤ g.M := by
  calc
    _ ≤ ∑ _ ∈ g.S, (1:ℝ) := sum_le_sum fun i hi => div_le_self zero_le_one (one_le_pow₀ (g.fees i hi))
    _ = g.S.card := by simp
    _ ≤ _ := by exact_mod_cast (card_le_card g.sub).trans (by simp)
theorem total_fee : ∑ i ∈ g.S, g.fee i ≤ 1 := by
  unfold fee
  rw [← sum_div,div_le_one g.mp]
  exact g.bounded
theorem time (hi : i ∈ g.S) : 8*g.M ≤ g.due i ∧ g.due i ≤ (8+g.L)*g.M := by
  obtain ⟨lo,up⟩ := mem_Ico.mp (g.sub hi)
  have e : (g.J:ℝ) ≤ i := by exact_mod_cast lo
  have e' : (i:ℝ) ≤ g.J+g.M := by exact_mod_cast up.le
  unfold due
  rw [g.level]
  constructor <;>linarith only [mul_le_mul_of_nonneg_left e g.drift.le,
    mul_le_mul_of_nonneg_left e' g.drift.le,mul_le_mul_of_nonneg_right g.limit g.mp.le]

theorem max_time (hi : i ∈ g.S) : g.due i ≤ (g.M:ℝ)^2 := by
  have h : 8+g.L ≤ g.M := by linarith [g.span,g.lge,g.base,g.b_le,g.margin]
  exact (g.time hi).2.trans ((mul_le_mul_of_nonneg_right h g.mp.le).trans_eq (sq _).symm)

end Board
end BorderRank.Tripod.Capped.Rect.HeatFlow
