import BorderRank.SteeringHalve

/-! The screened continuation between halving boundaries. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border GoodPath
universe u

structure Payoff where
  f : Position → ℝ
  prob : ∀ y, 0 ≤ f y ∧ f y ≤ 1

variable {F : Type u} [Field F] {G : Goal F} {d k j u n e C : ℕ}
    {A : Frame d k} {O : Origin k C} {κ : ℝ}
    {a b : Position → Sizes} {l : Position → Targets.Plan} {as : Position → Lists}
    {δ : ℕ → ℝ} {f : Payoff}

def front (O : Origin k C) (δ : ℕ → ℝ) (κ : ℝ) (d j e : ℕ)
    (a : Position → Sizes) (as : Position → Lists) (f : Payoff) : Job where
  len := a
  live x := O.legal x.1 ∧ At O e x.2
  chance x := screen (roundedKernel δ) κ d j (as x.1) f.f x.2
  prob x _ := screen_prob _ _ _ _ _ f.prob x.2

theorem front_cov (hc : G.C=C+8) (he : e ≤ 4*Clock.R k) :
    (A.layer (front O δ κ d j e a as f)).Covered G.C := by
  apply encloses (c:=O.c) (c':=O.c)
  intro x hx
  rw [hc]
  exact ⟨Origin.legal.covered hx.1,At.covered hx.2 he⟩

theorem first_half [Infinite F] (t : Test κ d) (hk : 200 ≤ k)
    (hc : G.C=C+8) (he : e+1 ≤ 4*Clock.R k) (hu : Clock.R k ≤ u) (ht : u+1 ≤ 4*Clock.R k)
    (h : A.Valid j (u+1)) {rest : Position → Lists}
    (split : ∀ y, O.legal y →
      as y = Targets.halving (l y)::rest y ∧ δ j = 1/(Clock.R k:ℝ)^13 ∧
      (l y).length=count d k j ∧ (∀ i, 0 < b y i) ∧ size (b y) = Clock.M k u ∧
      (∀ i, a y i = b y i + (l y).count i * Clock.unit k (u+1) (Frame.D d k j)))
    (pay : ∀ B : Frame d k, B.Valid (j+1) u → B.σ+reduction (Clock.R k) ≤ cap d (j+1) u →
      proves G B (front O δ κ d (j+1) (e+1) b rest f)) :
    proves G A (front O δ κ d j e a as f) := by
  have hr : 32 ≤ Clock.R k := by have := Clock.large hk;omega
  let T : Tail O u := ⟨b,fun x => screen (roundedKernel δ) κ d (j+1) (rest x.1) f.f x.2,
    fun _ _ => screen_prob _ _ _ _ _ f.prob _,fun y hy => (split _ hy).2.2.2.1,
    fun y hy => (split _ hy).2.2.2.2.1⟩
  have cov := front_cov (A:=A) (O:=O) (a:=a) (as:=as) (δ:=δ) (κ:=κ) (j:=j) (e:=e)
    (f:=f) hc (by omega)
  apply promote h cov
  intro B hb ready _
  have hm := prepare hb ready t.large hr ht hu
  have runpaid := halvings (A:=B) (T:=T) (l:=l) t hk hc he hu hm le_rfl
    (fun y hy => (split _ hy).2.2.1) pay
  apply relabel (A:=B) (front_cov hc (by omega)) _ runpaid
  intro x hx hp
  obtain ⟨hx,hy⟩ := hx
  obtain ⟨eq,step,hl,_,_,diff⟩ := split x.1 hx
  change 0 < screen (roundedKernel δ) κ d j (as x.1) f.f x.2 at hp
  rw [eq,screen] at hp
  split at hp
  · refine ⟨x,⟨hx,At.enter hy ‹_›⟩,funext (fun i => (diff i).symm),rfl,?_⟩
    change screen (roundedKernel δ) κ d j (as x.1) f.f x.2 ≤ _
    rw [eq,screen,ite_eq_left ‹_›]
    simp only [roundedKernel,step,Targets.halving,hl]
    exact le_rfl
  exact (lt_irrefl _ hp).elim

theorem peel {ys : Lists} {a c : Sizes}
    (h : Lengths δ d k j (u+1) ys a c) (hy : 0 < ys.length) :
    ∃ (l : Targets.Plan) (b : Sizes) (rest : Lists),
      (ys = Targets.halving l::rest ∧ δ j = 1/(Clock.R k:ℝ)^13 ∧
      l.length=count d k j ∧ (∀ i, 0 < b i) ∧ size b = Clock.M k u ∧
      (∀ i, a i = b i + l.count i * Clock.unit k (u+1) (Frame.D d k j))) ∧
      Lengths δ d k (j+1) u rest b c := by
  cases h with
  | nil => simp at hy
  | cons step h hb sum diff tail =>
    exact ⟨_,_,_,⟨rfl,step,h,hb,sum,diff⟩,tail⟩

def exitJob (k : ℕ) (a : Sizes) (f : Payoff) : Job where
  len _ := a
  live x := x.1=x.2 ∧ fresh (Clock.R k) x.2
  chance x := f.f x.2
  prob _ _ := f.prob _

theorem to_exit [Infinite F] (t : Test κ d) (hk : 200 ≤ k)
    (hc : G.C=C+8) (he : e+n ≤ 4*Clock.R k) (he' : 0 < e+n)
    {v : ℕ} (hu : Clock.R k ≤ v) (ht : v+n ≤ 4*Clock.R k)
    (h : A.Valid j (v+n)) (hσ : 0 < e → A.σ+reduction (Clock.R k) ≤ cap d j (v+n))
    {c : Sizes} (hl : ∀ y, O.legal y →
      Lengths δ d k j (v+n) (as y) (a y) c ∧ (as y).length=n)
    (pay : ∀ B : Frame d k, B.Valid (j+n) v → B.σ+reduction (Clock.R k) ≤ cap d (j+n) v →
      proves G B (exitJob k c f)) :
    proves G A (front O δ κ d j e a as f) := by
  induction n generalizing e j A as a with
  | zero =>
    rw [Nat.add_zero] at hσ h
    rw [Nat.add_zero] at pay
    have last := pay A h (hσ (by omega))
    apply relabel (front_cov hc (by omega)) _ last
    intro x hx _
    obtain ⟨hx,hy⟩ := hx
    obtain ⟨hlen,hn⟩ := hl _ hx
    have heq := List.eq_nil_of_length_eq_zero hn
    rw [heq] at hlen
    have ha : a x.1 = c := by cases hlen;rfl
    refine ⟨(x.2,x.2),⟨rfl,hy.fine (by omega),hy.grid.2⟩,ha.symm,rfl,?_⟩
    simp only [front,heq,screen,exitJob,le_refl]
  | succ n ih =>
    have hsplit (x : Position) (hx : O.legal x) :=
      peel (hl _ hx).1 (by rw [(hl _ hx).2]; omega)
    choose! l b rest H using hsplit
    apply first_half (l:=l) (b:=b) (rest:=rest) t hk hc (by omega) (hu.trans (Nat.le_add_right v n)) ht h
      (fun y hy => (H _ hy).1)
    intro B hb hb'
    apply ih (by omega) (by omega) (by omega) hb (fun _ => hb')
    · intro y hy
      have hlen := (hl _ hy).2
      rw [(H _ hy).1.1,List.length_cons] at hlen
      exact ⟨(H _ hy).2,by omega⟩
    rwa [show j+1+n = j+(n+1) by omega]

end BorderRank.Steering.Frame
