import BorderRank.TrackingGame
import BorderRank.TrackingTerminal

/-! Each elementary action has an exact interpretation on the
polynomial and auxiliary tensors. A stop or a restart costs at most one
discarded group. Splitting uses the simultaneous Farey release. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Finset Steering Stock
open scoped Classical
universe u

structure Node where
  a : Sizes
  x : Position
  X : ℝ
  H : ℕ
  K : ℕ
  v : ℝ

def Node.w (a : Node) := actual a.X a.x
def Node.raw (F : Type u) [Field F] (a : Node) :=
  station F a.a a.w a.x.out a.H a.K

def target (F : Type u) [Field F] (w : Sizes) := matrix F (w 1) (w 2) (w 0)

variable {F : Type u} [Field F] {n : ℕ} {g : Goal F n}
    {e : ℝ} {a : Node} {j k D m r : ℕ} {z : Sizes}

structure Split (a : Node) (b : Bool → Node) (m : Move) (D p r : ℕ) (e L : ℝ) : Prop where
  low : 10 ≤ D
  high : p+2 ≤ 4*D^6
  height : 10*D^30 ≤ a.H
  interval : D^30*(a.H+(D^30)^2) ≤ a.K
  pos : ∀ i, 0 < a.a i
  size : (p+2)*r = Steering.size a.a
  decrement : ∀ q i, a.a i = (b q).a i + if i=m.target then r else 0
  wire : ∀ i, D^110 ≤ a.w i
  prob : m.θ = 1/((p:ℝ)+2)
  next : ∀ q, (b q).X = a.X-debit D ∧ (b q).H = a.H-4*D^30 ∧
    (b q).K = a.K+2*D^30 ∧ Follows m a.x q (b q).x
  pay : a.v ≤ exp (-(debit D))*((1-m.θ)*(b false).v + m.θ*(b true).v)
  bound : ∀ q, 0 ≤ (b q).v ∧ (b q).v ≤ L
  fee : 2*(D:ℝ)^60*L ≤ e

structure Cash (a : Node) (k : ℕ) : Prop where
  height : 4 ≤ a.H
  wire : ∀ i, a.H^2 ≤ a.w i
  size : ∀ i, i ≠ a.x.out → k ≤ a.a i

def validBill (a : Node) (k r : ℕ) (p : ℝ) :=
  0 ≤ p ∧ 0 < r ∧ (r:ℝ)*a.v*25^3 ≤ (a.H:ℝ)^6*k*p

inductive Action (g : Goal F n) (a : Node) (allowed : Node → Prop) (e : ℝ) : Prop where
  | wait : allowed a → Action g a allowed e
  | split {b : Bool → Node} {m : Move} {D p r : ℕ} {L : ℝ} :
      Split a b m D p r e L → (∀ q, allowed (b q)) → Action g a allowed e
  | stop {i : Fin n} {w z : Sizes} {k r : ℕ} :
      Cash a k → g.raw i = target F w →
      ThinMatmul.Border.Ranked r (target F z) →
      (∀ j, a.H*w j ≤ z j*(a.w j*a.K)) →
      validBill a k r (g.payout i) → g.payout i ≤ e → Action g a allowed e
  | renew {k B d : ℕ} {b : Node} :
      Cash a k → 0 < d → 0 < b.H → b.K = d*b.H →
      (∀ i, a.H*(b.w i*d) ≤ a.w i*a.K) → size b.a ≤ B →
      validBill a k (B*(216*b.H^6)) b.v → b.v ≤ e → allowed b → Action g a allowed e

theorem convert_mono {α : Type} {U : α → Raw F} {f : α → ℝ} {A : Raw F}
    {d x : ℝ} (h : convert A U x f d) (hd : d ≤ e) : convert A U x f e := by
  intro m
  obtain ⟨l,c,t⟩ := h m
  exact ⟨l,c.trans (add_le_add_right hd _),t⟩

theorem payment {p : ℝ} (h : validBill a k r p)
    (hp : p ≤ e) (hm : a.H^6 ≤ 25^3*m) (j : ℕ) :
    (j:ℝ)*a.v ≤ ((j*(m*k)/r : ℕ):ℝ)*p + e := by
  obtain ⟨pp,pr,b⟩ := h
  have u : (a.H:ℝ)^6 ≤ 25^3*m := by exact_mod_cast hm
  have t : (r:ℝ)*a.v ≤ m*k*p := by
    linarith only [b,mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ k*p by positivity)]
  have q : j*(m*k) < (j*(m*k)/r+1)*r := (Nat.div_lt_iff_lt_mul pr).mp (Nat.lt_succ_self _)
  have w : (j:ℝ)*(m*k:ℝ) ≤ ((j*(m*k)/r:ℕ)+1:ℝ)*r := by exact_mod_cast q.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ))
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right w pp,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r)]


def active (l : List Node) (x : Node) := if x ∈ l then x.v else 0

theorem work [Infinite F] {l : List Node} (he : 0 ≤ e)
    (action : Action g a (fun b => b ∈ l) e) :
    convert (a.raw F) (g.live (Node.raw F)) a.v (g.value (active l)) e := by
  have live (x : Node) (hx : x ∈ l) : g.value (active l) (.inl x) = x.v := by
    simp [Goal.value,active,hx]
  cases action with
  | wait hx =>
    apply unary _ (.inl a)
    intro j
    exact ⟨j,by rw [live _ hx];exact le_add_of_nonneg_right he,ThinMatmul.Border.Deg.refl _⟩
  | @split b m D p r L h hl =>
    have eb (q : Bool) : (b q).a = (b false).a := by
      funext i
      have := h.decrement q i;have := h.decrement false i
      omega
    refine convert_mono ?_ h.fee
    apply execute (Y := a.X-debit D) (y := fun q => (b q).x)
      (z := fun q => Sum.inl (b q)) h.low h.high h.height h.interval h.pos h.size
      (h.decrement false) h.wire h.prob le_rfl (fun q => (h.next q).2.2.2)
    · intro q
      change (b q).raw F = _
      rw [Node.raw,Node.w,(h.next q).1,(h.next q).2.1,(h.next q).2.2.1,eb]
    · intro q;rw [live _ (hl q)];exact h.bound q
    rw [live _ (hl _),live _ (hl _)]
    exact h.pay
  | @stop i w z k r cash eq rank fit t fee =>
    obtain ⟨m,hm,pay⟩ := Run.emit F a.x.out cash.height cash.wire cash.size rank fit
    apply unary _ (.inr i)
    intro j
    refine ⟨_,payment t fee hm j,?_⟩
    change ThinMatmul.Border.Deg _ (copies _ (g.raw i))
    rw [eq]
    exact pay j
  | @renew k B d b cash hd hp eq fit hs t fee next =>
    obtain ⟨m,hm,pay⟩ := Run.renew F a.x.out b.x.out cash.height cash.wire cash.size hd hp fit b.a hs
    apply unary _ (.inl b)
    intro j
    refine ⟨j*(m*k)/(B*(216*b.H^6)),?_,?_⟩
    · rw [live _ next];exact payment t fee hm j
    change ThinMatmul.Border.Deg _ (copies _ (b.raw F))
    unfold Node.raw; rw [eq]
    exact pay j

end BorderRank.Tracking
