import BorderRank.SteeringMartingaleShapeBuild

/-! # Realization of schedules in a given direction -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Finset Real
open scoped Classical
variable {n k₀ d j : ℕ} {B A δ : ℝ} {g : Direction} (p : Route n k₀)

def biased (g : Direction) (p : Route n k₀) (j : ℕ) (x : Position) :=
  g.z + Move.bias g.z (p.r j^5) x

theorem bias_good (hg : Large g d k₀) (hj : j < p.N) {x : Position}
    (ha : 0 ≤ A) (hδ : 0 ≤ δ)
    (hx : check g.z p.r B A δ j x) :
    Interior g (biased g p j x) ∧ ‖g.z-biased g p j x‖ ≤ g.c ∧
      ‖g.z-biased g p j x‖ ≤ 1/p.r (j+1)^2 := by
  have hs := p.step hg.scale hj
  have hr := (phase_root_lower p hg.scale (j := j+1) hj)
  have h₁ : ‖g.z-biased g p j x‖ ≤ 1/p.r (j+1)^2 := by
    rw [biased,sub_add_cancel_left,norm_neg]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/p.r (j+1)^2)).mpr
    exact fun i => Move.phase_bias ha hδ hs.pos hs.mono hx.1 i
  have h₂ : 1/g.c ≤ p.r (j+1) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hs.pos.le (by decide : 5 ≠ 0)
    linarith only [hr.2,hg.bias,hh]
  have h₃ : ‖g.z-biased g p j x‖ ≤ g.c := h₁.trans
    ((one_div_le (pow_pos hs.pos 2) g.pos).mpr
      (h₂.trans (le_self_pow₀ hs.lower (by decide))))
  refine ⟨⟨?_,?_⟩,h₃,h₁⟩
  · rw [Fin.sum_univ_three]
    change total (g.z+_) = 1
    rw [total_add,g.normalized,Move.bias_center g.positive g.normalized]
    norm_num
  · intro i
    have h₄ := (coord_le _ i).trans h₃
    rw [Pi.sub_apply,abs_le] at h₄
    linarith [g.lower i]

def Usable (g : Direction) (p : Route n k₀) (d j : ℕ) (a b : Sizes) (x : Position) (as : Lists) : Prop :=
  Realized g p.delta d (p.k j) (p.first j) (p.u j) (p.u j-p.u (j+1)) a b g.z (biased g p j x) as

def Feasible (g : Direction) (p : Route n k₀) (d : ℕ) (B A δ : ℝ) (j : ℕ) (a b : Sizes) :=
  ∀ x, check g.z p.r B A δ j x → ∃ as, Usable g p d j a b x as

theorem phase_exists (hg : Large g d k₀) (B : ℝ) (ha₀ : 0 ≤ A) (hδ : 0 ≤ δ)
    (hj : j < p.N) {b : Sizes} (hb : Narrow g (p.k j) (p.u (j+1)) b) :
    ∃ a, Narrow g (p.k j) (p.u j) a ∧ Feasible g p d B A δ j a b := by
  let m := p.u j-p.u (j+1)-1
  have h₁ : p.u (j+1)+m+1=p.u j := by have := p.dec hj; unfold m;omega
  have h₂ : p.first j + (m+1)=p.first (j+1) := by
    have := p.sum hj.le
    have := p.sum (j := j+1) hj
    omega
  have h₃ : duration (p.k j) ≤ m+1 := by have := p.span _ hj; omega
  have hg' := hg.mono (p.low _ hj.le)
  obtain ⟨a,ha,hf⟩ := base_profile hg'.scale hg.seed (p.base j hj) h₃ hb (p.first j)
  refine ⟨a,by rwa [← h₁],?_⟩
  intro x hx
  have hr (i : ℕ) (hi : i ∈ Ico (p.first j) (p.first j+(m+1))) :
      p.delta i = 1/(R (p.k j):ℝ)^13 := p.delta_eq hj (by rwa [h₂] at hi)
  obtain ⟨hv,he,_⟩ := bias_good p hg hj ha₀ hδ hx
  obtain ⟨as,hs⟩ := assemble hg' (p.base j hj) hr (base_interior g) hv he hf
  refine ⟨as,?_⟩
  rwa [h₁,show m+1 = p.u j-p.u (j+1) by omega] at hs

theorem usable_plan {S : Schedule} {a b : Sizes} {x : Position}
    (hg : Large g d k₀) (ha₀ : 0 ≤ A) (hδ : 0 ≤ δ) (hj : j < p.N) (hfirst : S.first = p.first)
    (hx : check g.z p.r B A δ j x)
    (h : Usable g p d j a b x (S.plan j x)) :
    Planned S p.delta p.r (p.eps d) (p.loss d) g.z g.c j x := by
  have ht : p.first j + (p.u j-p.u (j+1)) = p.first (j+1) := by
    have := p.sum hj.le
    have := p.sum (j := j+1) hj
    have := p.dec hj
    omega
  have hc := h.length
  obtain ⟨hv,_,hb⟩ := bias_good p hg hj ha₀ hδ hx
  obtain ⟨F,hF,hbal⟩ := h.balanced
  unfold Planned
  dsimp only
  rw [hfirst]
  refine ⟨by rw [hc,ht],?_,norm_simplex hv.1 hv.lo,?_,_,F,?_,?_,hbal⟩
  · rw [hc,Route.r,Route.r,root_pow,root_pow,Nat.cast_sub (p.dec hj).le]
    ring
  · rw [h.rounded,tickCost,ht]
    exact le_rfl
  · rw [invCost,ht,Route.eps]
    apply sum_le_sum
    intro i _
    unfold err
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  · rw [div_eq_mul_one_div]
    exact hF.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

def StageLink (g : Direction) (p : Route n k₀) (j : ℕ) (b c : Sizes) : Prop :=
  Narrow g (p.k j) (p.u (j+1)) b ∧
    (p.k (j+1) = p.k j → b = c) ∧
    (p.k (j+1) ≠ p.k j → Fresh g (p.k j) (p.u (j+1)) b)

theorem link_exists (hg : Large g d k₀) (hj : j < p.N) {c : Sizes}
    (hc : Narrow g (p.k (j+1)) (p.u (j+1)) c) :
    ∃ b, StageLink g p j b c := by
  by_cases h : p.k (j+1) = p.k j
  · exact ⟨c,h ▸ hc,fun _ => rfl,fun h' => (h' h).elim⟩
  obtain ⟨b,hb⟩ := fresh_exists (hg.mono (p.low _ hj.le)) (p.base _ hj)
  exact ⟨b,hb.1,fun h' => (h h').elim,fun _ => hb⟩

theorem profiles (hg : Large g d k₀) (B : ℝ) (ha₀ : 0 ≤ A) (hδ : 0 ≤ δ) (i : ℕ) (hi : i ≤ p.N) :
    ∃ start exit : ℕ → Sizes,
      (∀ j, i ≤ j → j ≤ p.N → Narrow g (p.k j) (p.u j) (start j)) ∧
      ∀ j, i ≤ j → j < p.N → StageLink g p j (exit j) (start (j+1)) ∧
        Feasible g p d B A δ j (start j) (exit j) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    obtain ⟨b,hb⟩ := fresh_exists hg (le_refl (R k₀))
    refine ⟨fun _ => b,fun _ => b,?_,by intros;omega⟩
    intro j hj hj'
    rw [show j = p.N by omega,p.endStage,p.stop]
    exact hb.1
  | of_succ i hi ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    obtain ⟨v,hv⟩ := link_exists p hg hi (ha _ le_rfl hi)
    obtain ⟨u,hu,hf⟩ := phase_exists p hg B ha₀ hδ hi hv.1
    refine ⟨fun j => if j=i then u else a j,fun j => if j=i then v else b j,?_,?_⟩
    · intro j hj hj'
      dsimp only
      by_cases h : j=i
      · subst j;simpa using hu
      · rw [ite_eq_right h]
        exact ha j (by omega) hj'
    · intro j hj hj'
      dsimp only
      rw [ite_eq_right (by omega : j+1 ≠ i)]
      by_cases h : j=i
      · subst j;simpa using And.intro hv hf
      · rw [ite_eq_right h,ite_eq_right h]
        exact hb j (by omega) hj'

theorem build_exists (hg : Large g d k₀) (B : ℝ) (ha₀ : 0 ≤ A) (hδ : 0 ≤ δ) :
    ∃ S : Schedule, Nonempty (Build g p S d B A δ) := by
  obtain ⟨a,b,ha,hb⟩ := profiles p hg B ha₀ hδ 0 (Nat.zero_le _)
  have h (j : ℕ) (hj : j < p.N) (x : Position) (hx : check g.z p.r B A δ j x) :=
    (hb j (Nat.zero_le _) hj).2 x hx
  choose! plan hplan using h
  let S : Schedule := ⟨roundedKernel p.delta,g.κ,d,p.first,plan,
    check g.z p.r B A δ⟩
  refine ⟨S,⟨⟨a,b,rfl,rfl,rfl,rfl,rfl,
    fun j hj => ha j (Nat.zero_le _) hj,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.1,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.2.1,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.2.2,
    fun j hj x hx => (hplan j hj x hx).lengths,
    fun j hj x hx => (hplan j hj x hx).length,
    fun j hj x hx => usable_plan p hg ha₀ hδ hj rfl hx (hplan j hj x hx)⟩⟩⟩

end BorderRank.Steering.GoodPath.Shape
