import BorderRank.SteeringRestart
import BorderRank.SteeringCenter
import BorderRank.SteeringMartingaleSuccess

/-! Apply the phase construction to the actual screened probability. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real GoodPath
open scoped Classical
universe u

variable {F : Type u} [Field F] {G : Goal F} {k m d j C u v : ℕ}
    {A : Frame d k} {O : Origin k C} {κ : ℝ} {a b : Sizes} {f : Payoff}
    {S : Schedule} {n k₀ : ℕ} {B : ℝ} {p : Clock.Route n k₀}

theorem phase_run [Infinite F] (t : Test κ d) (hk : 200 ≤ k)
    (hc : G.C=C+8) (hu : u ≤ 4*Clock.R k) (hv : Clock.R k ≤ v) (lt : v < u)
    (h : A.Valid j u)
    {g : Payoff} {δ : ℕ → ℝ} {plan : Position → Lists}
    (paths : ∀ y, O.accept y →
      Lengths δ d k j u (plan y) a b ∧ (plan y).length=u-v)
    (wf : ∀ y, g.f y ≤ screen (roundedKernel δ) κ d j (plan y) f.f y)
    (pay : ∀ T : Frame d k, T.Valid (j+(u-v)) v →
      T.σ+reduction (Clock.R k) ≤ cap d (j+(u-v)) v → proves G T (exitJob k b f)) :
    proves G A (beginJob O a g) := by
  have hs := show v+(u-v)=u by omega
  have frontPay : proves G A (front O δ κ d j 0 (fun _ => a) plan f) := by
    apply to_exit (n:=u-v) t hk hc (by omega) (by omega) hv (by omega)
      (by rwa [hs]) (by omega) _ pay
    intro x hx
    rw [hs]
    exact paths x hx.1
  apply relabel (begin_cov hc) _ frontPay
  intro x hx _
  exact ⟨(x.2,x.2),⟨hx.2,Origin.legal.at_zero hx.2⟩,rfl,rfl,wf _⟩

theorem passage_with [Infinite F] {O : Origin m C} (t : Test κ d)
    (hk : 200 ≤ m) (hc : G.C=C+8) (hj : Clock.R k ≤ d+j ∨ m=k)
    (h : A.Valid j v) (hs : A.σ+reduction (Clock.R k) ≤ cap d j v)
    (ha : m=k → a=b)
    (hb : m≠k → ∀ H K, K+H ≤ Clock.R k^240 → ∀ o : Fin 3, Slack a b o H K (2^2200))
    (mode : m=k ∨ (m+1=k ∧ v = Clock.R k))
    (hf : ∀ x, 0 < f.f x → O.accept x ∧ wireTest κ d j x)
    (pay : ∀ T : Frame d m, T.Valid j v → proves G T (beginJob O b f)) :
    proves G A (exitJob k a f) := by
  rcases mode with rfl | ⟨rfl,rfl⟩
  · exact stay hc (fun x hx => (hf x hx).1) (ha rfl) (pay _ h)
  exact restart_with hc t hk (by omega) h hs (hb (by omega)) hf pay

def survival (S : Schedule) (l j : ℕ) : Payoff :=
  ⟨value S l j,value_prob S l j⟩

/-- The geometric and stochastic data required by the tensor construction. -/
structure Blueprint (p : Clock.Route n k₀) (S : Schedule) (d C : ℕ) where
  start : ℕ → Sizes
  exit : ℕ → Sizes
  kernel : S.K = roundedKernel p.delta
  first : S.first = p.first
  seed : S.d = d
  center : ℕ → Triple
  near : ∀ j ≤ p.N, ∀ x, S.accept j x → ∀ i,
    |x.gain i - center j i| ≤ C*(Clock.R (p.k j):ℝ)
  same : ∀ j < p.N, p.k (j+1) = p.k j → exit j = start (j+1)
  crop : ∀ j < p.N, p.k (j+1) ≠ p.k j →
    ∀ H K, K+H ≤ Clock.R (p.k j)^240 → ∀ o : Fin 3, Slack (exit j) (start (j+1)) o H K (2^2200)
  lengths : ∀ j < p.N, ∀ x, S.accept j x →
    Lengths p.delta d (p.k j) (p.first j) (p.u j) (S.plan j x) (start j) (exit j)
  count : ∀ j < p.N, ∀ x, S.accept j x → (S.plan j x).length = p.u j - p.u (j+1)

def Blueprint.origin (data : Blueprint p S d C) (j : ℕ) (hj : j ≤ p.N) :
    Origin (p.k j) C := ⟨S.accept j,data.center j,data.near _ hj⟩

def square_plan (b : Build p S d B) (hk : 200 ≤ k₀) : Blueprint p S d (radius B) where
  start := b.start
  exit := b.exit
  kernel := b.kernel
  first := b.first
  seed := b.seed
  center j _ := 4/9*Phase.paid (n*log 2) (p.u j*log 2)
  near j hj x hx := window p hk le_rfl le_rfl hj (by rw [← b.accept];exact hx)
  same := b.same
  lengths := b.lengths
  count := b.count
  crop := by
    intro j hj hne H K haux o
    have hm := ((p.next _ hj).resolve_left hne).1
    have hk' := hk.trans (p.low (j+1) hj)
    have ha := b.reset _ hj hne
    have hb := b.narrow (j+1) hj
    rw [← hm] at ha haux
    apply Clock.crop hk' (by rw [hm];exact p.base _ hj) GoodPath.thirds _ ha.2 _ haux
    · intro i
      unfold GoodPath.thirds
      linarith only [GoodPath.R_lower (show 200 ≤ p.k (j+1)+1 by omega)]
    intro i
    apply (hb.2 i).trans
    apply le_of_eq
    rw [R_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    norm_num [GoodPath.thirds]

theorem required_in (data : Blueprint p S d C) {l : ℕ} (hl : j+l=p.N)
    (x : Position) (h : 0 < (survival S l j).f x) :
    S.accept j x ∧ wireTest S.κ d (p.first j) x := by
  change 0 < value S l j x at h
  cases l with
  | zero =>
    rw [value,data.seed,data.first] at h
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
  | succ l =>
    rw [value,data.seed,data.first] at h
    split at h
    · rename_i hx
      have hj : j < p.N := by omega
      have hn := data.count j hj x hx
      cases he : S.plan j x with
      | nil => rw [he,List.length_nil] at hn;have := p.dec hj;omega
      | cons a as =>
        rw [he,screen] at h
        split at h
        · exact ⟨hx,‹_›⟩
        exact (lt_irrefl _ h).elim
    exact (lt_irrefl _ h).elim

theorem scale_le (p : Clock.Route n k₀) (hj : j ≤ p.N) : Clock.R (p.k j) ≤ Clock.R (p.k 0) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by have := p.next _ (by omega : j < p.N);omega : p.k (j+1) ≤ p.k j)) (ih (by omega))

theorem travel [Infinite F] (b : Blueprint p S d C) (hk : 200 ≤ k₀)
    (t : Test S.κ d) (hc : G.C=C+8) (hn : 2*Clock.R (p.k 0) ≤ n)
    {l : ℕ} (hl : j+l=p.N) {A : Frame d (p.k j)}
    (h : A.Valid (p.first j) (p.u j))
    (terminal : ∀ T : Frame d (p.k p.N), T.Valid (p.first p.N) (p.u p.N) →
      proves G T (beginJob (b.origin p.N le_rfl) (b.start p.N) (survival S 0 p.N))) :
    proves G A (beginJob (b.origin j (by omega)) (b.start j) (survival S l j)) := by
  induction l generalizing j with
  | zero =>
    rw [Nat.add_zero] at hl
    subst j
    exact terminal _ h
  | succ l ih =>
    have hj : j < p.N := by omega
    have h₁ := p.sum hj.le
    have h₂ := p.sum (j:=j+1) hj
    have lt := p.dec hj
    have step : p.first j+(p.u j-p.u (j+1))=p.first (j+1) := by omega
    apply phase_run (f:=survival S l (j+1)) (plan:=S.plan j) (δ:=p.delta)
      (v:=p.u (j+1)) (b:=b.exit j)
      t (hk.trans (p.low _ hj.le)) hc (p.top _ hj) (p.base _ hj) lt h
    · exact fun y hy => ⟨b.lengths _ hj y hy,b.count _ hj y hy⟩
    · intro y
      have r := value_step S l j y
      rw [b.kernel,b.first,b.seed] at r
      exact r
    intro T hz hr
    rw [step] at hz hr
    have hnext := p.next _ hj
    have le : Clock.R (p.k j) ≤ d+p.first (j+1) ∨ p.k (j+1) = p.k j := by
      rcases hnext with a|⟨_,a⟩
      · exact Or.inr a
      have := scale_le p hj.le
      omega
    apply passage_with (O:=b.origin (j+1) hj) t (hk.trans (p.low _ hj)) hc le hz hr
      (b.same _ hj) (b.crop _ hj) hnext
    · exact required_in b (by omega)
    exact fun B hb => ih (by omega) hb

end BorderRank.Steering.Frame
