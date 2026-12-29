import BorderRank.TrackingProtocol

/-! Complete tensor realization of a schedule specified by numerical
transitions and the border rank of each terminal residual product. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Finset Steering Stock Tripod Tripod.Sharing
open scoped Classical
universe u
variable {F : Type u} [Field F] {n : ℕ} {g : Goal F n}
    {d e : ℝ} {l : List Node} {a : Node}

inductive Schedule (g : Goal F n) : List Node → ℝ → Prop where
  | empty : Schedule g [] 0
  | step {l t : List Node} {d e : ℝ} : Schedule g t d →
      0 ≤ e → (∀ x ∈ l, 0 < x.v → Action g x (fun b => b ∈ t) e) →
      Schedule g l (d + (l.length+n:ℕ)*e)

theorem Schedule.run [Infinite F] (s : Schedule g l d) :
    g.pays (Node.raw F) (active l) d := by
  induction s with
  | empty => exact g.complete _ (by intro i;simp [active])
  | @step l t d e _ he act ih =>
    apply Goal.step ih l _ _ he le_rfl
    · intro x h
      by_contra hn
      simp [active,hn] at h
    intro x h
    by_cases hx : x ∈ l
    · rw [active,ite_eq_left hx] at h ⊢
      exact work he (act x hx h)
    simp [active,hx] at h

def priceWeight (F : Type u) [Field F] (α : ℝ) (J : ℕ) (b : Fin n → ℕ) (i : Fin n) :=
  (b i:ℝ) / br (batch (b i) (input F α (J+i.val)))

def request (F : Type u) [Field F] (w : Sizes) := mm F (w 1) (w 2) (w 0)

def orders (F : Type u) [Field F] (α : ℝ) (J : ℕ) (b : Fin n → ℕ)
    (V : ℕ) (w : Fin n → Sizes) : Goal F n where
  raw i := target F (fun j => w i j * V)
  target i := (request F (w i)).prod (square F V)
  payout := priceWeight F α J b
  paid _ := Contact.mm_split F _ _ _ _ _ _

def labels (a : Node) (m r : ℕ) := m * (Run.cost a.a a.H * (r*r*r))

theorem Schedule.launch [Infinite F] (s : Schedule g l d) (inList : a ∈ l)
    {w r b m : ℕ} (hh : 0 < a.H) (hb : 0 < b) (hk : a.K=b*a.H)
    (hw : ∀ i, a.w i ≤ r*w) :
    returns g.target g.payout (batch (labels a m r) (square F (w*b))) (m*a.v - d) := by
  have h := Goal.start s.run a m
  rw [active,ite_eq_left inList] at h
  apply h.before _ le_rfl
  apply ofThin_deg (A := copies (labels a m r) (matrix F (w*b) (w*b) (w*b))) (B := copies m (a.raw F))
  apply (Run.use (Run.seed F a.a a.x.out hh hb w r) m).trans
  apply independently
  unfold Node.raw
  rw [hk]
  exact trim F _ (fun _ _ => le_rfl) hw

/-- Each terminal decision specifies only integer sizes w of the
missing product and its numerical fitting inequalities. -/
structure Journey (F : Type u) [Field F] (α : ℝ) (J : ℕ) (b : Fin n → ℕ)
    (V a t : ℕ) (y : ℝ) (Q : ℝ) where
  ship : Node
  ready : List Node
  root : ship ∈ ready
  scale : ℕ
  factor : ℕ
  readers : ℕ
  amount : ℕ
  cost : 0 < labels ship amount factor
  bound : (labels ship amount factor:ℝ) ≤ 2*Q
  high : 0 < ship.H
  pos : 0 < readers
  interval : ship.K=readers*ship.H
  side : V=scale*readers
  enough : ∀ i, ship.w i ≤ factor*scale
  w : Fin n → Sizes
  fits : ∀ i, a ≤ 2^(J+i.val) * w i 1 ∧ a ≤ 2^(J+i.val) * w i 2 ∧
    t ≤ width α (2^(J+i.val)) * w i 0
  loss : ℝ
  plan : Schedule (orders F α J b V w) ready loss
  paid : y ≤ amount*ship.v - loss
  limited : y ≤ 1

theorem Journey.issue [Infinite F] {α y : ℝ} {J a V t : ℕ} {b : Fin n → ℕ} {h : Arms}
    (s : Contact F h) (j : Journey F α J b V a t y (s.f (mm F a a t))) :
    Adds s α J b (square F V) (mm F a a t) y := by
  obtain ⟨m,go,fee⟩ := j.plan.launch j.root j.high j.pos j.interval j.enough (m := j.amount)
  refine ⟨j.limited,_,fun i => request F (j.w i),m,j.cost,j.bound,?_,?_,?_⟩
  · rw [← j.side] at go
    exact go
  · intro i
    obtain ⟨u,v,w⟩ := j.fits i
    exact (mm_multiply F _ _ _ _ _ _).trans (mm_crop F u v w)
  apply j.paid.trans
  simpa only [orders,priceWeight,mul_div_assoc] using fee

end BorderRank.Tracking
