import BorderRank.SteeringChain
import BorderRank.SteeringCapacity
import BorderRank.SteeringWireSize
import BorderRank.SteeringMartingaleLengths

/-!
Charge tensor rounding and the finite-state pooling loss to the same
discount. The ledger can therefore be passed to a continuation even
when its future length and the coarse scale change.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Real
open scoped Classical
universe u

def ceiling : ℝ := 30000

structure Goal (F : Type u) [Field F] where
  C : ℕ
  ok : Tensor F → Prop

structure Frame (d k : ℕ) where
  a : ℕ
  i : ℕ
  H : ℕ
  K : ℕ
  σ : ℝ

structure Job where
  len : Position → Sizes
  live : Live → Prop
  chance : Live → ℝ
  prob : ∀ x, live x → 0 ≤ chance x ∧ chance x ≤ 1

namespace Frame
open Layer
variable {d k m D p r : ℕ} {F : Type u} [Field F]
    {G : Goal F} {A : Frame d k} {B : Frame d m} {J J' : Job}

def width (A : Frame d k) := (d:ℝ) - A.σ - log A.a

def layer (A : Frame d k) (J : Job) : Layer where
  R := Clock.R k
  H := A.H
  K := A.K
  X := A.width
  σ := A.σ
  len := J.len
  chance x := if J.live x then J.chance x else 0
  nonneg x := by split; exact (J.prob x ‹_›).1; exact le_rfl
  bound x := by split; exact (J.prob x ‹_›).2; exact zero_le_one
  positive := by unfold Clock.R; positivity

def owes (G : Goal F) (A : Frame d k) := (ceiling-A.σ)*unitCost G.C ceiling

def proves (G : Goal F) (A : Frame d k) (J : Job) :=
  Stock.pays (tensor F (A.layer J)) (A.layer J).score (owes G A) G.ok

theorem has {x : Live} (h : 0 < (A.layer J).chance x) :
    J.live x ∧ 0 < J.chance x := by
  change 0 < if J.live x then J.chance x else 0 at h
  split at h
  · exact ⟨‹_›,h⟩
  · exact (lt_irrefl _ h).elim

theorem live {x : Live} (h : J.live x) : (A.layer J).chance x = J.chance x :=
  ite_eq_left h

theorem encloses {c c' : Triple}
    (h : ∀ x, J.live x → Position.grid (2*Clock.R k) G.C c x.1 ∧
      Position.grid (2*Clock.R k) G.C c' x.2) : (A.layer J).Covered G.C :=
  ⟨c,c',fun x hx => h x (has hx).1⟩

theorem consume [Infinite F] (step : Jump (A.layer J) (B.layer J'))
    (cov : (A.layer J).Covered G.C) (hσ : A.σ + 1/(Clock.R k:ℝ)^816 ≤ B.σ)
    (hs : B.σ ≤ ceiling) (pay : proves G B J') : proves G A J := by
  have h := backward step cov hs pay
  have hu : 0 ≤ unitCost G.C ceiling := by unfold unitCost; positivity
  have he : owes G B + due (A.layer J) G.C ceiling ≤ owes G A := by
    change _ + unitCost G.C ceiling/(Clock.R k:ℝ)^816 ≤ _
    unfold owes
    rw [← mul_one_div]
    linarith only [mul_le_mul_of_nonneg_right hσ hu]
  intro xs hx
  exact h xs (he.trans_lt hx)

theorem free (cov : (A.layer J).Covered G.C)
    (step : ∀ x, 0 < (A.layer J).score x →
      Stock.convert (tensor F (A.layer J) x) (tensor F (B.layer J'))
        ((A.layer J).score x) (B.layer J').score 0)
    (hσ : B.σ = A.σ) (pay : proves G B J') : proves G A J := by
  obtain ⟨c,c',grid⟩ := cov
  obtain ⟨l,_,hl⟩ := Position.cover
    (by have := (A.layer J).positive; omega : 1 ≤ 2*(A.layer J).R) G.C c c'
  apply Stock.backward pay l _ step le_rfl
  · unfold owes; rw [hσ,mul_zero,add_zero]
  intro x hx
  exact hl _ _ (grid x (scored hx)).1 (grid x (scored hx)).2

theorem relabel (cov : (A.layer J).Covered G.C)
    (h : ∀ x, J.live x → 0 < J.chance x → ∃ y : Live, J'.live y ∧
      J'.len y.1 = J.len x.1 ∧ y.2=x.2 ∧ J.chance x ≤ J'.chance y)
    (pay : proves G A J') : proves G A J := by
  apply free cov _ rfl pay
  intro x hx
  obtain ⟨hx,hp⟩ := has (scored hx)
  obtain ⟨y,hy,hl,he,hq⟩ := h x hx hp
  apply Stock.unary _ y
  intro n
  refine ⟨n,?_,?_⟩
  · rw [add_zero,score,score,live hx,live hy]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq (price_pos (A.layer J)).le) (Nat.cast_nonneg _)
  · change Deg (copies n (station F (J.len x.1) (actual A.width x.2) x.2.out A.H A.K))
      (copies n (station F (J'.len y.1) (actual A.width y.2) y.2.out A.H A.K))
    rw [hl,he]
    exact Deg.refl _

theorem cost_le (hd : 1 ≤ D) (hr : D ≤ Clock.R k) {n : ℕ} (hn : n ≤ 816) :
    1/(Clock.R k:ℝ)^816 ≤ 100/(D:ℝ)^n := by
  apply (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (D:ℝ)^n)
    ((pow_le_pow_right₀ (by exact_mod_cast hd : (1:ℝ) ≤ D) hn).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr : (D:ℝ) ≤ Clock.R k) 816))).trans
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Frame
end BorderRank.Steering
