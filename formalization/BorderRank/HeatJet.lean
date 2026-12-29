import BorderRank.HeatKernel
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {v u x y f g c L w : ℝ} {i j k : ℤ}

theorem Scale.B.inflate (b : s.B u i x) (h : u ≤ v) : s.B v i x :=
  b.le.trans (mul_le_mul_of_nonneg_left h (s.pp i).le)
theorem Scale.B.grow (b : s.B u i x) (h : s.B v j u) : s.B v (i+j) x :=
  b.le.trans (by rw [← s.product,mul_assoc]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.le) (s.pp _).le)
theorem Scale.B.scale (b : s.B u i x) (t : ℝ) : s.B (|t| * u) i (t*x) := by
  unfold B
  rw [abs_mul,mul_left_comm (s.p i)]
  exact mul_le_mul_of_nonneg_left b.le (abs_nonneg _)
theorem Scale.B.total (b : s.B u i x) (a : s.B v i y) : s.B (u+v) i (x+y) := by
  unfold B
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add b.le a.le)
theorem Scale.B.finite {ι : Type} (S : Finset ι) {f g : ι → ℝ}
    (a : ∀ t ∈ S, s.B (g t) i (f t)) : s.B (∑ t ∈ S, g t) i (∑ t ∈ S, f t) := by
  unfold B
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t h => (a t h).le)

structure Jet where
  val : ℝ
  lin : ℝ
  tm : ℝ
  quad : ℝ

namespace Jet
def gen (p : Jet) (r : ℝ) := p.tm + p.lin + r*p.quad
def atStep (p : Jet) (L c w : ℝ) := p.val+p.lin*(L+c)+p.tm*w+p.quad*L^2/2
def plus (p q : Jet) := Jet.mk (p.val+q.val) (p.lin+q.lin) (p.tm+q.tm) (p.quad+q.quad)
def mul (p : Jet) (f : ℝ) := Jet.mk (f*p.val) (f*p.lin) (f*p.tm) (f*p.quad)
def sum {ι : Type} (S : Finset ι) (F : ι → Jet) :=
  Jet.mk (∑ i ∈ S, (F i).val) (∑ i ∈ S, (F i).lin)
    (∑ i ∈ S, (F i).tm) (∑ i ∈ S, (F i).quad)
def single (m n a r X Y : ℝ) := Jet.mk 1 (dr n a X Y) (dt m a r X) (drr n a X Y)
theorem gen_sum {ι : Type} (S : Finset ι) (F : ι → Jet) (r : ℝ) :
    (sum S F).gen r = ∑ i ∈ S, (F i).gen r := by simp [gen,sum,mul_sum,sum_add_distrib]
theorem gen_mul (p : Jet) (f r : ℝ) : (p.mul f).gen r = f*p.gen r := by simp [gen,mul];ring
theorem gen_plus (p q : Jet) (r : ℝ) : (p.plus q).gen r = p.gen r + q.gen r := by
  simp [gen,plus];ring

structure Models (s : Scale) (v : ℝ) (p : Jet) (f L c w : ℝ) : Prop where
  lin : s.B v 130 p.lin
  tm : s.B v 240 p.tm
  quad : s.B v (-6160) p.quad
  diff : s.B v 0 (f - p.atStep L c w)

variable {p q : Jet}
theorem Models.firstOrder (b : Models s v p f L c w) (h : Kick s L c w) :
    s.B v 1810 (f - p.val - p.lin*L) := by
  have a := (b.lin.right h.quad).sum (b.tm.right h.time)
  have d := ((b.quad.right h.lin.sq).right (B.scalar (1/2)))
  exact ((b.diff.sum (a.sum d)).up).eq (by unfold atStep;ring)

theorem Models.plus (a : Models s v p f L c w) (b : Models s u q g L c w) :
    Models s (v+u) (p.plus q) (f+g) L c w :=
  ⟨a.lin.total b.lin,a.tm.total b.tm,a.quad.total b.quad,
    (a.diff.total b.diff).eq (by simp [atStep,Jet.plus];ring)⟩

theorem Models.mul (a : Models s v p f L c w) (t : ℝ) :
    Models s (|t| * v) (p.mul t) (t*f) L c w :=
  ⟨a.lin.scale _,a.tm.scale _,a.quad.scale _,
    (a.diff.scale t).eq (by simp [atStep,Jet.mul];ring)⟩

theorem Models.inflate (a : Models s v p f L c w) (h : v ≤ u) :
    Models s u p f L c w :=
  ⟨a.lin.inflate h,a.tm.inflate h,a.quad.inflate h,a.diff.inflate h⟩

theorem Models.finite {ι : Type} (S : Finset ι) {P : ι → Jet} {v f : ι → ℝ}
    (a : ∀ i ∈ S, Models s (v i) (P i) (f i) L c w) :
    Models s (∑ i ∈ S, v i) (sum S P) (∑ i ∈ S, f i) L c w := by
  refine ⟨B.finite S (fun i h => (a i h).lin),B.finite S (fun i h => (a i h).tm),
    B.finite S (fun i h => (a i h).quad),?_⟩
  apply (B.finite S (fun i h => (a i h).diff)).eq
  simp [sum,atStep,sum_mul,sum_div,sum_add_distrib,sum_sub_distrib]

theorem single_model {X Y m n a r : ℝ} (b : Param s u m n a r X Y) (h : Kick s L c w)
    (e : s.B v 110 (|x| * u)) :
    Models s v ((single m n a r X Y).mul x) (x*exp (stepLog m n a r X Y L c w)) L c w := by
  refine ⟨((b.slope.scale x).grow e).up,((b.clock.scale x).grow e).up,
    ((b.curvature.scale x).grow e).up,?_⟩
  exact ((((b.expansion h).scale x).grow e).up).eq (by simp [atStep,single,mul];ring)

end Jet
end BorderRank.Tripod.Capped.Heat
