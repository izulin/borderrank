import BorderRank.SteeringMartingaleBuild

/-! # Realization of every finite phase route -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Finset Real
open scoped Classical

variable {n k₀ d j : ℕ} {B : ℝ} (p : Route n k₀)

theorem phase_root_lower (hk : 200 ≤ k₀) (hj : j ≤ p.N) :
    4 ≤ p.r j ∧ (R k₀:ℝ)/2 ≤ p.r j^5 := by
  have h₁ : R k₀ ≤ p.u j := by
    rcases hj.eq_or_lt with h | h
    · rw [h,p.stop]
    · exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (p.low j hj)).trans
        ((p.base _ h).trans (p.dec h).le)
  have hs : (R k₀:ℝ)/2 ≤ (p.r j)^5 := by
    rw [Route.r,root_pow]
    linarith [mul_le_mul_of_nonneg_left logtwo.1 (Nat.cast_nonneg (α := ℝ) (p.u j)),
      show (R k₀:ℝ) ≤ p.u j by exact_mod_cast h₁]
  refine ⟨?_,hs⟩
  by_contra! h
  have h₂ := pow_le_pow_left₀ (root_nonneg (p.u j)) h.le 5
  change p.r j^5 ≤ 4^5 at h₂
  linarith [R_lower hk]

def biased (p : Route n k₀) (j : ℕ) (x : Position) :=
  thirds + Move.bias thirds (p.r j^5) x

theorem bias_good (hk : 200 ≤ k₀) (hj : j < p.N) {x : Position}
    (hx : check thirds p.r B 0 0 j x) :
    Interior (biased p j x) ∧ ‖thirds-biased p j x‖ ≤ 1/12 ∧
      ‖thirds-biased p j x‖ ≤ 1/p.r (j+1)^2 := by
  have hs := p.step hk hj
  have hr := (phase_root_lower p hk (j := j+1) hj).1
  have h₁ : ‖thirds-biased p j x‖ ≤ 1/p.r (j+1)^2 := by
    rw [biased,sub_add_cancel_left,norm_neg]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/p.r (j+1)^2)).mpr
    exact fun i => Move.phase_bias le_rfl le_rfl hs.pos hs.mono hx.1 i
  have h₂ := h₁.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<12)
    (by nlinarith : 12 ≤ p.r (j+1)^2))
  refine ⟨⟨?_,?_⟩,h₂,h₁⟩
  · rw [Fin.sum_univ_three]
    change total (thirds+_) = 1
    rw [total_add,thirds_total,Move.bias_center (fun _ => by norm_num [thirds]) thirds_total]
    norm_num
  · intro i
    have h₃ := (coord_le _ i).trans h₂
    rw [Pi.sub_apply,abs_le] at h₃
    change -(1/12) ≤ 1/3-biased p j x i ∧ 1/3-biased p j x i ≤ 1/12 at h₃
    linarith

def Usable (p : Route n k₀) (d j : ℕ) (a b : Sizes) (x : Position) (as : Lists) : Prop :=
  Realized p.delta d (p.k j) (p.first j) (p.u j) (p.u j-p.u (j+1)) a b thirds (biased p j x) as

def Feasible (p : Route n k₀) (d : ℕ) (B : ℝ) (j : ℕ) (a b : Sizes) :=
  ∀ x, check thirds p.r B 0 0 j x → ∃ as, Usable p d j a b x as

theorem phase_exists (hk : 200 ≤ k₀) (hd : 10 ≤ d) (B : ℝ)
    (hj : j < p.N) {b : Sizes} (hb : Narrow (p.k j) (p.u (j+1)) b) :
    ∃ a, Narrow (p.k j) (p.u j) a ∧ Feasible p d B j a b := by
  let m := p.u j-p.u (j+1)-1
  have h₁ : p.u (j+1)+m+1=p.u j := by have := p.dec hj; unfold m;omega
  have h₂ : p.first j + (m+1)=p.first (j+1) := by
    have := p.sum hj.le
    have := p.sum (j := j+1) hj
    omega
  have h₃ : duration (p.k j) ≤ m+1 := by have := p.span _ hj; omega
  have hk' := hk.trans (p.low _ hj.le)
  obtain ⟨a,ha,hf⟩ := base_profile hk' hd (p.base j hj) h₃ hb (p.first j)
  refine ⟨a,by rwa [← h₁],?_⟩
  intro x hx
  have hr (i : ℕ) (hi : i ∈ Ico (p.first j) (p.first j+(m+1))) :
      p.delta i = 1/(R (p.k j):ℝ)^13 := p.delta_eq hj (by rwa [h₂] at hi)
  obtain ⟨hv,he,_⟩ := bias_good p hk hj hx
  obtain ⟨as,hs⟩ := assemble hk' hd (p.base j hj) hr thirds_interior hv he hf
  refine ⟨as,?_⟩
  rwa [h₁,show m+1 = p.u j-p.u (j+1) by omega] at hs

theorem usable_plan {S : Schedule} {a b : Sizes} {x : Position}
    (hk : 200 ≤ k₀) (hj : j < p.N) (hfirst : S.first = p.first)
    (hx : check thirds p.r B 0 0 j x)
    (h : Usable p d j a b x (S.plan j x)) :
    Planned S p.delta p.r (p.eps d) (p.loss d) thirds (1/6) j x := by
  have ht : p.first j + (p.u j-p.u (j+1)) = p.first (j+1) := by
    have := p.sum hj.le
    have := p.sum (j := j+1) hj
    have := p.dec hj
    omega
  have hc := h.length
  obtain ⟨hv,_,hb⟩ := bias_good p hk hj hx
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

def StageLink (p : Route n k₀) (j : ℕ) (b c : Sizes) : Prop :=
  Narrow (p.k j) (p.u (j+1)) b ∧
    (p.k (j+1) = p.k j → b = c) ∧
    (p.k (j+1) ≠ p.k j → Fresh (p.k j) (p.u (j+1)) b)

theorem link_exists (hk : 200 ≤ k₀) (hj : j < p.N) {c : Sizes}
    (hc : Narrow (p.k (j+1)) (p.u (j+1)) c) :
    ∃ b, StageLink p j b c := by
  by_cases h : p.k (j+1) = p.k j
  · exact ⟨c,h ▸ hc,fun _ => rfl,fun h' => (h' h).elim⟩
  obtain ⟨b,hb⟩ := fresh_exists (hk.trans (p.low _ hj.le)) (p.base _ hj)
  exact ⟨b,hb.1,fun h' => (h h').elim,fun _ => hb⟩

theorem profiles (hk : 200 ≤ k₀) (hd : 10 ≤ d) (B : ℝ) (i : ℕ) (hi : i ≤ p.N) :
    ∃ start exit : ℕ → Sizes,
      (∀ j, i ≤ j → j ≤ p.N → Narrow (p.k j) (p.u j) (start j)) ∧
      ∀ j, i ≤ j → j < p.N → StageLink p j (exit j) (start (j+1)) ∧
        Feasible p d B j (start j) (exit j) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    obtain ⟨b,hb⟩ := fresh_exists hk (le_refl (R k₀))
    refine ⟨fun _ => b,fun _ => b,?_,by intros;omega⟩
    intro j hj hj'
    rw [show j = p.N by omega,p.endStage,p.stop]
    exact hb.1
  | of_succ i hi ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    obtain ⟨v,hv⟩ := link_exists p hk hi (ha _ le_rfl hi)
    obtain ⟨u,hu,hf⟩ := phase_exists p hk hd B hi hv.1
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

theorem build_exists (hk : 200 ≤ k₀) (hd : 10 ≤ d) (B : ℝ) :
    ∃ S : Schedule, Nonempty (Build p S d B) := by
  obtain ⟨a,b,ha,hb⟩ := profiles p hk hd B 0 (Nat.zero_le _)
  have h (j : ℕ) (hj : j < p.N) (x : Position) (hx : check thirds p.r B 0 0 j x) :=
    (hb j (Nat.zero_le _) hj).2 x hx
  choose! plan hplan using h
  let S : Schedule := ⟨roundedKernel p.delta,Move.rate (1/6/8)/2,d,p.first,plan,
    check thirds p.r B 0 0⟩
  refine ⟨S,⟨⟨a,b,rfl,rfl,rfl,rfl,rfl,
    fun j hj => ha j (Nat.zero_le _) hj,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.1,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.2.1,
    fun j hj => (hb _ (Nat.zero_le _) hj).1.2.2,
    fun j hj x hx => (hplan j hj x hx).lengths,
    fun j hj x hx => (hplan j hj x hx).length,
    fun j hj x hx => usable_plan p hk hj rfl hx (hplan j hj x hx)⟩⟩⟩

end BorderRank.Steering.GoodPath
