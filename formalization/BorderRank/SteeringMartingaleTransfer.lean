import BorderRank.SteeringMartingaleMoments

/-!
# Corrected moments of an actual finite list of moves

The reduction uses two approximation estimates. They concern the
discrepancy between the shape noise and the reset martingale, and
the error in the pathwise price identity. In particular no separate
covariance or fourth moment assumptions on the shape noise are needed.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real
namespace Move

def read (p : Triple) (y : Position → Triple) (x : Position) : Phase :=
  ⟨y x,dot p x.gain⟩

def observed (p : Triple) (y : Position → Triple) (as : List Move) (x : Position) : Law Phase :=
  (run as x).map (read p y)

def proxy (as : List Move) (x : Position) : Law Tracked := walk as ⟨x,0⟩

theorem observed_eq (p : Triple) (y : Position → Triple) (as : List Move) (x : Position)
    (f : Phase → ℝ) :
    (observed p y as x).expect f =
      (proxy as x).expect (fun z => f (read p y z.pos)) := by
  rw [observed,Law.expect_map,proxy,project as _ (fun z => f (read p y z))]

variable {P D R d s t : ℝ} {p : Triple} {as : List Move} {x : Position} {y : Position → Triple}

theorem price_absolute {α : Type*} {μ : Law α} {h : ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P) (hh : 0 ≤ h)
    {b : Triple} (hb : ∀ i, |b i| ≤ d) {e : α → Triple}
    (he : ∀ i, |μ.expect (fun z => e z i)| ≤ 1+D) :
    |μ.expect (fun z => priceChange p b (e z) h)| ≤ 12*P*(h*d^2 + d*(1+D)) := by
  have hd := (abs_nonneg _).trans (hb 0)
  have hterm (i j k : Fin 3) :
      |p i*(h*(b j*b k) + (b j*μ.expect (fun z => e z k) +
      b k*μ.expect (fun z => e z j))/2)| ≤ P*(h*d^2 + d*(1+D)) := by
    rw [abs_mul,abs_of_nonneg (hp i).1]
    apply mul_le_mul (hp i).2 _ (abs_nonneg _) ((hp i).1.trans (hp i).2)
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg hh,abs_mul,sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb j) (hb k) (abs_nonneg _) hd) hh
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_mul,mul_two]
      exact add_le_add (mul_le_mul (hb j) (he k) (abs_nonneg _) hd)
        (mul_le_mul (hb k) (he j) (abs_nonneg _) hd)
  let term := fun i j k : Fin 3 => p i*(h*(b j*b k)+(b j*μ.expect (fun z => e z k) +
    b k*μ.expect (fun z => e z j))/2)
  have heq : μ.expect (fun z => priceChange p b (e z) h) =
      4*(term 0 1 2 + term 1 2 0 + term 2 0 1) := by
    unfold term
    have hs (z : α) : priceChange p b (e z) h =
        4*(p 0*(h*(b 1*b 2)+(b 1*e z 2+b 2*e z 1)/2)
          + p 1*(h*(b 2*b 0)+(b 2*e z 0+b 0*e z 2)/2)
          + p 2*(h*(b 0*b 1)+(b 0*e z 1+b 1*e z 0)/2)) := by
      simp only [priceChange,quad,Pi.add_apply]
      ring
    simp only [hs,Law.expect_mul,Law.expect_add,Law.expect_div,Law.expect_const]
  rw [heq,abs_le]
  unfold term
  constructor <;> linarith only [abs_le.mp (hterm 0 1 2),abs_le.mp (hterm 1 2 0),abs_le.mp (hterm 2 0 1)]

def estimate (P D R d h u J : ℝ) (hp : 0 ≤ P) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hb : 0 ≤ d) (hh : 0 ≤ h) (hu : 0 ≤ u) (hj : 0 ≤ J) : Phase.Bounds where
  A := 1+D
  U := 2*h+2*(1+D)
  J := 6*P*J + 2*(R+12*P*(h*d^2+d*(1+D))) +
    12*P*(2*((2*h+2*(1+D))/u + u*(1+D)))
  K := 144*P^2*(8*(3*h+4*h^2+D))
  R := R
  pos := by refine ⟨?_,?_,?_,?_,?_⟩ <;> positivity

theorem mesh_nonneg (as : List Move) : 0 ≤ meshCost as := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact add_nonneg (sq_nonneg _) ih

/-- Reduction of the five phase moments to a fourth moment of the
discrepancy and a first moment of the price residual. -/
theorem transfer {u : ℝ} (hu : 0 < u) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hb : ∀ i, |Phase.bias s (read p y x) i| ≤ d)
    (ht : duration as = s-t)
    (herr : ∀ i, (proxy as x).expect (fun z =>
      (Phase.noise s t (read p y x) (read p y z.pos) i-z.M i)^4) ≤ D)
    (hres : (observed p y as x).expect (fun z =>
      |Phase.residual p s t (read p y x) z|) ≤ R) :
    Phase.Moments p s t (read p y x) (observed p y as x)
      (estimate P D R d (duration as) u (meshCost as) ((hp 0).1.trans (hp 0).2)
        hd hr ((abs_nonneg _).trans (hb 0)) (duration_nonneg as) hu.le (mesh_nonneg as)) := by
  let h := duration as
  let μ := proxy as x
  let e := fun z : Tracked => Phase.noise s t (read p y x) (read p y z.pos)
  have hh : 0 ≤ h := duration_nonneg as
  have hm (i : Fin 3) :
      μ.expect (fun z => z.M i^2) ≤ h ∧ μ.expect (fun z => z.M i^4) ≤ 3*h+4*h^2 := by
    simpa [μ,h,proxy] using moment_walk as ⟨x,0⟩ i
  have he (i : Fin 3) :
      |μ.expect (fun z => e z i)| ≤ 1+D ∧
      μ.expect (fun z => e z i^2) ≤ 2*h+2*(1+D) ∧
      μ.expect (fun z => e z i^4) ≤ 8*(3*h+4*h^2+D) := by
    exact μ.approx_moments (fun z => z.M i) (fun z => e z i)
      (by simpa [μ,proxy] using mean_walk as ⟨x,0⟩ i) (hm i).1 (hm i).2 (herr i)
  have hq := μ.quad_second hp e (fun i => (he i).2.2)
  have hp' := price_absolute (μ := μ) (e := e) hp (h := s-t)
    (ht ▸ duration_nonneg as) hb (D := D) (fun i => (he i).1)
  rw [observed_eq] at hres
  have hp'' := (μ.abs_expect (fun z => Phase.residual p s t (read p y x)
    (read p y z.pos))).trans hres
  change |μ.expect (fun z => dot p z.pos.gain-dot p x.gain-(s-t) -
    priceChange p (Phase.bias s (read p y x)) (e z) (s-t))| ≤ R at hp''
  rw [Law.expect_sub,Law.expect_sub,Law.expect_sub,Law.expect_const,Law.expect_const] at hp''
  have hprice : |μ.expect (fun z => dot p z.pos.gain)-dot p x.gain-(s-t)| ≤
      R + 12*P*(h*d^2+d*(1+D)) := by
    unfold h
    rw [ht]
    let Z := μ.expect (fun z => priceChange p (Phase.bias s (read p y x)) (e z) (s-t))
    rw [← sub_add_cancel (μ.expect (fun z => dot p z.pos.gain)-dot p x.gain-(s-t)) Z]
    exact (abs_add_le _ _).trans (add_le_add hp'' hp')
  have hcross (i j : Fin 3) :
      |μ.expect (fun z => e z i*e z j) - μ.expect (fun z => z.M i*z.M j)| ≤
        2*((2*h+2*(1+D))/u + u*(1+D)) :=
    μ.approx_cross hu (fun z => z.M i) (fun z => z.M j) (fun z => e z i) (fun z => e z j)
      ((hm i).1.trans (by linarith)) (he j).2.1 (herr i) (herr j)
  have hc := μ.quad_transfer hp Tracked.M e hcross
  have ht' : 2*dot p x.gain ≤ μ.expect (deficit p) ∧
      μ.expect (deficit p) ≤ 2*dot p x.gain + 6*P*meshCost as := by
    simpa [μ,proxy,deficit,quad] using trace_walk hp as ⟨x,0⟩
  unfold deficit at ht'
  rw [Law.expect_sub,Law.expect_mul] at ht'
  unfold Phase.Moments
  simp only [observed_eq]
  refine ⟨fun i => (he i).1,fun i => (he i).2.1,?_,hq,hres⟩
  change |μ.expect (fun z => quad p (e z))-2*(s-t)| ≤
    6*P*meshCost as + 2*(R+12*P*(h*d^2+d*(1+D))) +
      12*P*(2*((2*h+2*(1+D))/u + u*(1+D)))
  have hz := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num)
    ((hp 0).1.trans (hp 0).2)) (mesh_nonneg as)
  rw [abs_le] at hc hprice ⊢
  constructor <;> linarith only [ht',hc,hprice,hz]

end Move
end BorderRank.Steering
