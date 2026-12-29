import BorderRank.FlowOrder

/-! A phase starting inside the controlled region ends in the larger
eligibility region. The same calendar therefore remains available. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {g : Board} {K : ℕ} {u : ℝ} {x : Position} {I : Finset ℕ} {i : ℕ}

theorem scale_change {s t : Scale} (h : t.p 6400 ≤ 2*s.p 6400) :
    t.p 6397 ≤ 2*s.p 6397 := by
  rcases le_total t.q s.q with hs|hs
  · have a : t.p 6397 ≤ s.p 6397 := zpow_le_zpow_left₀ (by decide) t.pos.le hs
    linarith only [a,s.pp 6397]
  have a : s.p 3 ≤ t.p 3 := zpow_le_zpow_left₀ (by decide) s.pos.le hs
  apply le_of_mul_le_mul_left _ (s.pp 3)
  have v := mul_le_mul_of_nonneg_right a (t.pp 6397).le
  rw [show t.p 3*t.p 6397=t.p 6400 from t.product _ _] at v
  rw [mul_left_comm,show s.p 3*s.p 6397=s.p 6400 from s.product _ _]
  exact v.trans h

namespace Earliest
variable (a : Earliest g K u x I i)
include a
theorem region (hK : g.order K) (e : ¬g.emergencyAt u x i) (h : 3*g.b ≤ 2*g.T x i) :
    Region (g.s x) a.l (g.r x) (g.n x) := by
  refine ⟨a.good.1,a.costs,fun j hj => ?_,fun j hj => (a.win e).trans (a.least j hj),
    a.hot e,fun j _ => ?_,hK a.toLive,g.scale _,g.radius _⟩
  · change 3*g.b ≤ 2*g.T x j
    linarith only [h,a.least j hj]
  · change g.Λ-g.w*j ≤ ((⌈g.Λ⌉₊+1:ℕ):ℝ)
    push_cast
    linarith only [Nat.le_ceil g.Λ,mul_nonneg g.drift.le (Nat.cast_nonneg j)]

theorem stable (e : ¬g.emergencyAt u x i) (h : 3*g.b ≤ 2*g.T x i)
    {z : Position} (ht : g.t x ≤ g.t z)
    (w : g.t z-g.t x ≤ (g.s x).p 759) (b : |g.r z-g.r x| ≤ (g.s x).p 4000) :
    g.eligible z I := by
  let s := g.s x
  have t := a.good.2.1.trans ht
  have y := scale_change (s:=s) (t:=g.s z) (by
    have v : s.p 4000 ≤ s.p 6400 := s.mono (by decide)
    linarith only [(abs_le.mp b).2,g.scale x,g.scale z,v])
  have hl : 1 ≤ s.p 759 := by simpa using s.mono (show (0:ℤ) ≤ 759 by decide)
  have h₁ := (s.grow 759).trans (s.mono (show (759:ℤ)+1 ≤ 6397 by decide))
  have h₂ := (s.grow 6397).trans (s.mono (show (6397:ℤ)+1 ≤ 6399 by decide))
  have l : g.t x < g.n x+1 := Nat.lt_floor_add_one _
  have f : (g.n z:ℝ) ≤ g.t z := Nat.floor_le t
  refine ⟨a.good.1,t,fun j hj => ?_⟩
  have v : g.T x i ≤ g.T z j+s.p 759+1 := by
    have p := a.least j hj
    unfold Board.T at p ⊢
    linarith only [p,l,f,w]
  constructor <;>linarith only [h₁,h₂,a.win e,h,v,y,hl]

theorem step (advance : Advance) (hK : g.order K)
    (e : ¬g.emergencyAt u x i) (h : 3*g.b ≤ 2*g.T x i) {t : ℝ}
    (p : (g.s x).p 740 ≤ t) (p' : t ≤ (g.s x).p 750) :
    ∃ d : Triple, total d = 0 ∧ ‖d‖ ≤ g.g.c ∧
      ∀ (ε : ℝ) (μ : Law Position), 0 ≤ ε → ε ≤ 1/(g.M:ℝ)^10 →
        Estimates g.g.z (phaseK g.g.c) t ε d x μ →
        μ.All (fun z => g.t x ≤ g.t z) →
        g.best K u x ≤ μ.expect (g.best K (u+t)) := by
  have q : 1 ≤ (g.s x).q*g.g.c :=
    g.interior.trans (mul_le_mul_of_nonneg_right
      (by linarith [g.broad x,g.span,g.lge]) g.g.pos.le)
  obtain ⟨d,v,r,w⟩ := advance (g.s x) g.g a.l x g.α g.normalization u t
    q a.good.2.1 (a.region hK e h) p p' (a.pos.trans_eq a.eq)
  refine ⟨d,v,r,?_⟩
  intro ε μ he hu est ht
  rw [a.eq]
  exact w ε μ he (fun j hj => hu.trans (a.inverse j hj)) est ht _ (g.nonneg K (u+t))
    fun _ b c f => g.below a.sub (a.stable e h b c f)
end Earliest
end BorderRank.Tripod.Capped.Rect.HeatFlow
