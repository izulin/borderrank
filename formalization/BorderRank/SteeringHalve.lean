import BorderRank.SteeringTracking

/-! Execute a halving whose list of targets depends on the phase entrance.
The number of targets is shared by all paths, so each step still consists
of a single pooled layer. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real Targets
universe u

variable {F : Type u} [Field F] {G : Goal F} {d k j u n e C : ℕ}
    {A : Frame d k} {O : Origin k C} {κ : ℝ}

structure Tail (O : Origin k C) (u : ℕ) where
  b : Position → Sizes
  f : Live → ℝ
  legal : ∀ x, O.legal x.1 → 0 ≤ f x ∧ f x ≤ 1
  pos : ∀ y, O.legal y → ∀ i, 0 < b y i
  sum : ∀ y, O.legal y → size (b y) = Clock.M k u

variable {T : Tail O u} {l : Position → Plan}

def runLen (T : Tail O u) (d j : ℕ) (l : Position → Plan) (y : Position) : Sizes :=
  fun i => T.b y i + (l y).count i * Clock.unit k (u+1) (D d k j)

def run (T : Tail O u) (κ : ℝ) (d j e n : ℕ) (l : Position → Plan) : Job where
  len := runLen T d j l
  live x := O.legal x.1 ∧ Inside O κ d j e n x.2
  chance x := (Move.rounded (1/(Clock.R k:ℝ)^13) (moves (count d k j-1) (l x.1)) x.2).expect
    (fun y => T.f (x.1,y))
  prob _ h := GoodPath.probability _ (fun _ => T.legal _ h.1)

theorem run_size (hk : 200 ≤ k) (hu : Clock.R k ≤ u)
    (x : Position) (hx : O.legal x) (hl : (l x).length = n+1) :
    (count d k j - 1 + n + 2)*Clock.unit k (u+1) (D d k j) = size (runLen T d j l x) := by
  have m := Clock.mesh_exact hk (D_hi (d:=d) (k:=k) (j:=j)) (by omega : Clock.R k ≤ u+1)
  rw [Clock.M_double hk hu] at m
  have h₁ : Clock.M k u = count d k j * Clock.unit k (u+1) (D d k j) := by
    rw [mul_assoc] at m
    unfold count;omega
  have hp := count_pos (d:=d) (k:=k) (j:=j)
  have h₂ := total_count (l x)
  rw [Fin.sum_univ_three,hl] at h₂
  rw [show count d k j-1+n+2 = count d k j + ((l x).count 0+(l x).count 1+(l x).count 2)
    by omega,add_mul,← h₁,add_mul,add_mul]
  have s := T.sum x hx
  have h := T.pos x hx 0
  unfold size at s
  simp only [size,runLen]
  omega

theorem run_diff (x : Position) {i : Fin 3} {as : Plan} (hl : l x = i::as)
    (v : Fin 3) :
    runLen T d j l x v = runLen T d j (fun z => (l z).tail) x v +
      if v=i then Clock.unit k (u+1) (D d k j) else 0 := by
  simp only [runLen,hl,List.count_cons,List.tail_cons]
  by_cases eq : v=i
  · subst v; simp [add_mul, add_assoc]
  · simp [Ne.symm eq,eq]

theorem run_cov (hc : G.C=C+8) (he : e+1 ≤ 4*Clock.R k) :
    (A.layer (run T κ d j e n l)).Covered G.C := by
  apply encloses (c:=O.c) (c':=O.c)
  intro x hx
  rw [hc]
  exact ⟨Origin.legal.covered hx.1,Inside.covered hx.2 he⟩

theorem run_step [Infinite F] (t : Test κ d) (hk : 200 ≤ k)
    (hc : G.C=C+8) (he : e+1 ≤ 4*Clock.R k) (hu : Clock.R k ≤ u)
    (h : A.Middle j u (n+1)) (hn : n+1 ≤ count d k j)
    (hl : ∀ y, O.legal y → (l y).length = n+1)
    (pay : proves G (A.advance j) (run T κ d j e n (fun y => (l y).tail))) :
    proves G A (run T κ d j e (n+1) l) := by
  have hr : 32 ≤ Clock.R k := by have := Clock.large hk;omega
  have hp : count d k j-1+n+2 ≤ 4*D d k j^6 := by
    have hp : count d k j ≤ 2*D d k j^6 := Clock.mesh_le (D_min t.large hr)
    omega
  apply move_paid (r:=Clock.unit k (u+1) (D d k j)) h t.large hr hp (run_cov hc he) _ pay
  intro x hx _
  obtain ⟨hx,hy⟩ := hx
  have hlen := hl x.1 hx
  cases hlist : l x.1 with
  | nil => simp [hlist] at hlen
  | cons i as =>
    have ha : as.length = n := by rw [hlist,List.length_cons] at hlen;omega
    let a := Targets.act (count d k j-1+n) i
    let z := fun q : Bool => (x.1,jump k x.2 a q)
    refine ⟨a,z,fun v => (T.pos x.1 hx v).trans_le (Nat.le_add_right _ _),
      run_size hk hu x.1 hx hlen,fun _ => run_diff x.1 hlist,
      Inside.width hy t h hr,rfl,fun q => follow k x.2 a q,
      fun q => ⟨hx,Inside.next hy t.large hr i q⟩,?_⟩
    simp only [run,hlist,moves,ha,z,a,Move.rounded_step]
    exact le_rfl

def after (T : Tail O u) (e : ℕ) : Job where
  len := T.b
  live x := O.legal x.1 ∧ At O (e+1) x.2
  chance := T.f
  prob _ h := T.legal _ h.1

theorem halvings [Infinite F] (t : Test κ d) (hk : 200 ≤ k)
    (hc : G.C=C+8) (he : e+1 ≤ 4*Clock.R k) (hu : Clock.R k ≤ u)
    (h : A.Middle j u n) (hn : n ≤ count d k j)
    (hl : ∀ y, O.legal y → (l y).length=n)
    (pay : ∀ B : Frame d k, B.Valid (j+1) u → B.σ+reduction (Clock.R k) ≤ cap d (j+1) u →
      proves G B (after T e)) : proves G A (run T κ d j e n l) := by
  have hr : 32 ≤ Clock.R k := by have := Clock.large hk;omega
  induction n generalizing A l with
  | zero =>
    obtain ⟨hv,hb⟩ := h.close t.large hr
    apply relabel (run_cov hc he) _ (pay A hv hb)
    intro x hx _
    have h₁ := List.eq_nil_of_length_eq_zero (hl x.1 hx.1)
    refine ⟨x,⟨hx.1,Inside.exit hx.2⟩,?_,rfl,?_⟩
    · funext i; simp [after,run,runLen,h₁]
    · simp only [run,h₁,moves,Move.rounded,Law.expect,after,le_refl]
  | succ n ih =>
    apply run_step t hk hc he hu h hn hl
    apply ih (h.next t.large hr) (by omega)
    intro y hy
    rw [List.length_tail,hl y hy]
    omega

end BorderRank.Steering.Frame
