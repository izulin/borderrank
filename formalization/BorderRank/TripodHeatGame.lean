import BorderRank.TripodHeatScore

/-! Score of the best subset. The penalty follows the realized price
and the actual elapsed time. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath Scale
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

theorem log_two : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at h₁
  constructor <;> linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem rate_range : 1 ≤ rate ∧ rate ≤ 3 := by
  unfold rate
  constructor <;> linarith [log_two]

structure Contest where
  J : ℕ
  M : ℕ
  R : ℕ
  S : Finset ℕ
  f : ℕ → ℝ
  B₀ : ℝ
  C : ℝ
  d : ℝ
  Λ : ℝ
  α : ℝ
  base : 10^10 ≤ B₀
  root : 10^40 ≤ B₀^(1/6400:ℝ)
  cap : 10^35*B₀ ≤ C
  unit : 1 ≤ d
  many : 100*B₀*d^2 ≤ M
  level : Λ = 8*M+rate*J
  sub : S ⊆ Ico J (J+M)
  cut : ∀ i ∈ S, R ≤ i
  fees : ∀ i ∈ S, 1 ≤ f i
  weight : 1 ≤ (∑ i ∈ S, 1/f i^2)
  sparse : ∀ i ∈ S, near S (d^2) (fun j => 1/f j^2) i ≤ 8*logarithm (d^2) M*(1/f i^2)
  low : 0 ≤ α
  high : α ≤ √(M:ℝ)

namespace Contest
variable (g : Contest)

def b := g.B₀*g.d^2
def U := ∑ i ∈ g.S, 1/g.f i^2

def penalty (u : ℝ) (x : Position) :=
  exp (-2*(depth x-u))*g.U/(10^8*g.M)

def value (u : ℝ) (x : Position) :=
  best g.S g.f (remaining g.Λ x) g.b (radius (offset g.α x)) (g.penalty u x)

theorem nonempty : g.S.Nonempty := by
  by_contra h
  have h₁ := g.weight
  norm_num [not_nonempty_iff_eq_empty.mp h] at h₁

theorem up : 0 < g.U := zero_lt_one.trans_le g.weight

theorem base_le : g.B₀ ≤ g.b := le_mul_of_one_le_right
  (by linarith [g.base]) (one_le_pow₀ g.unit)
theorem b_ge : 1 ≤ g.b := by linarith [g.base,g.base_le]
theorem bp : 0 < g.b := zero_lt_one.trans_le g.b_ge
theorem Cbig : 10^10 ≤ g.C := by linarith [g.base,g.cap]
theorem Mbig : (10:ℝ)^10 ≤ g.M := by
  have h : 100*g.b ≤ g.M := by unfold b; linarith only [g.many]
  linarith only [h,g.base_le,g.base]
theorem mp : 0 < (g.M:ℝ) := by linarith [g.Mbig]
theorem ml : 1 ≤ (g.M:ℝ) := by linarith [g.Mbig]
theorem margin : 100*g.b ≤ g.M := by unfold b; linarith only [g.many]

theorem time_range {i : ℕ} (hi : i ∈ g.S) :
    5*g.M ≤ g.Λ-rate*i ∧ g.Λ-rate*i ≤ 8*g.M := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (g.sub hi)
  have hl' : (g.J:ℝ) ≤ i := by exact_mod_cast hl
  have hu' : (i:ℝ) ≤ g.J+g.M := by exact_mod_cast hu.le
  rw [g.level]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl' rate_pos.le,
    mul_le_mul_of_nonneg_left hu' rate_pos.le,
    mul_le_mul_of_nonneg_right rate_range.2 g.mp.le]

theorem scale (x : Position) :
    ∃ s : Scale, g.b+radius (offset g.α x) = s.p 6400 := by
  have h := radius_pos (offset g.α x)
  apply scale_exists (by linarith [g.bp])
  exact g.root.trans (rpow_le_rpow (by linarith [g.base]) (by linarith [g.base_le]) (by norm_num))

theorem penalty_pos (u : ℝ) (x : Position) : 0 < g.penalty u x := by
  unfold penalty
  have := g.up
  have := g.mp
  positivity

theorem penalty_change (u h : ℝ) (x y : Position) :
    g.penalty (u+h) y = g.penalty u x * exp (-2*stepPrice h x y) := by
  have he : stepPrice h x y = depth y-depth x-h := by rw [stepPrice,dot_sub,depth,depth]
  rw [penalty,penalty,he,show -2*(depth y-(u+h)) =
    -2*(depth x-u)+ -2*(depth y-depth x-h) by ring,exp_add]
  ring

theorem nonneg (u : ℝ) (x : Position) : 0 ≤ g.value u x := best_nonneg _ _ _ _ _ _

theorem one (lo : Reserve) (u : ℝ) (x : Position) : g.value u x ≤ 1 := by
  by_cases h : 0 < g.value u x
  · obtain ⟨I,_,a,e⟩ := active g.b_ge g.fees h
    exact e.le.trans (a.cap lo (radius_pos _) (g.penalty_pos _ _))
  · exact (not_lt.mp h).trans zero_le_one

end Contest

structure Live (g : Contest) (u : ℝ) (x : Position) (I : Finset ℕ) : Prop where
  sub : I ⊆ g.S
  time : 0 ≤ u
  good : Eligible I g.f (remaining g.Λ x) g.b
  pos : 0 < score I g.f (remaining g.Λ x) g.b (radius (offset g.α x)) (g.penalty u x)
  eq : g.value u x = score I g.f (remaining g.Λ x) g.b (radius (offset g.α x)) (g.penalty u x)

theorem live {g : Contest} {u : ℝ} {x : Position} (hu : 0 ≤ u) (h : 0 < g.value u x) :
    ∃ I, Live g u x I := by
  obtain ⟨I,hI,a,e⟩ := active g.b_ge g.fees h
  exact ⟨I,hI,hu,a,h.trans_eq e,e⟩

end BorderRank.Tripod.Capped.Heat
