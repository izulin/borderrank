import BorderRank.SteeringMartingaleShapeCuts

/-! # Mesh conditions depending on the least target mass -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Finset Real

structure Large (g : Direction) (d k : ℕ) : Prop where
  scale : 200 ≤ k
  seed : 10 ≤ d
  enough : 112 ≤ (d:ℝ)*g.c
  stage : 112 ≤ (R k:ℝ)*g.c
  floor : 2/(R k:ℝ)^7 ≤ Move.rate (g.c/8)
  bias : 2*(1/g.c)^5 ≤ R k

variable {g : Direction} {k k' d n j u : ℕ}

theorem Large.mono (h : Large g d k) (h' : k ≤ k') : Large g d k' := by
  have he : (R k:ℝ) ≤ R k' := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h'
  have hp : 0 < (R k:ℝ) := by unfold R;positivity
  exact ⟨h.scale.trans h',h.seed,h.enough,h.stage.trans (mul_le_mul_of_nonneg_right he g.pos.le),
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hp.le he 7)).trans h.floor,h.bias.trans he⟩

theorem Large.slots (h : Large g d k) (j : ℕ) :
    112 ≤ (GoodPath.slots d k j:ℝ)*g.c := by
  have hr := large h.scale
  have h₀ : 10 ≤ D d k j := by unfold D;have := h.seed;have := h.scale;omega
  have hm : (D d k j:ℝ) ≤ GoodPath.slots d k j := by
    exact_mod_cast (Nat.le_self_pow (by decide : 6 ≠ 0) (D d k j)).trans (mesh_ge _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hm g.pos.le)
  unfold D
  rw [Nat.cast_min,min_mul_of_nonneg _ _ g.pos.le]
  exact le_min (h.enough.trans (mul_le_mul_of_nonneg_right (by simp) g.pos.le)) h.stage

theorem Large.charge (h : Large g d k) (j : ℕ) :
    (GoodPath.slots d k j:ℝ)/(R k:ℝ)^13 ≤ Move.rate (g.c/8) := by
  have hr := large h.scale
  have h₁ : 10 ≤ D d k j := by unfold D;have := h.seed;have := h.scale;omega
  have hp : (0:ℝ) < R k := by unfold R;positivity
  have h₂ : (GoodPath.slots d k j:ℝ) ≤ 2*(R k:ℝ)^6 := by
    exact_mod_cast (mesh_le h₁).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (min_le_right _ _) 6))
  apply le_trans _ h.floor
  field_simp
  linarith only [h₂]

variable {a b : Sizes} {z v : Triple} {δ : ℕ → ℝ}

structure Realized (g : Direction) (δ : ℕ → ℝ) (d k j u n : ℕ) (a b : Sizes) (z v : Triple) (as : Lists) :
    Prop where
  length : as.length = n
  lengths : Lengths δ d k j u as a b
  rounded : roundCost δ j as = tickCost d k j n
  balanced : ∃ F, F ≤ 2*‖z-v‖ ∧ Balanced g.c δ v j as (invCost d k j n) F

theorem assemble (hg : Large g d k) (hu : R k ≤ u)
    (hr : ∀ i ∈ Ico j (j+(n+1)), δ i = 1/(R k:ℝ)^13)
    (hz : Interior g z) (hv : Interior g v) (he : ‖z-v‖ ≤ g.c)
    (hf : Fits (tick d k (j+n) u) (tick d k j (u+n)) (M k (u+n+1)) (M k u) z a b) :
    ∃ as, Realized g δ d k j (u+n+1) (n+1) a b z v as := by
  have hk := hg.scale
  have hd := hg.seed
  induction n generalizing j z a with
  | zero =>
    obtain ⟨m,hm,_⟩ := slots_even hk hd j
    have hm' : 56 ≤ (m:ℝ)*g.c := by
      have h := hg.slots j
      rw [hm,Nat.cast_mul,Nat.cast_ofNat] at h
      linarith
    have hl : 1 ≤ slots d k j := slots_pos _ _ _
    rw [Nat.add_zero, Nat.add_zero,M_double hk hu] at hf
    obtain ⟨l,h₁,h₂,h₃⟩ := last hl (tick_pos hk hu d j) (tick_slots hk hu d j) hf
    have h₄ := hr j (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have h₅ : l.length*δ j ≤ Move.rate (g.c/8) := by
      rw [h₄,h₁,mul_one_div]
      exact hg.charge j
    refine ⟨[Targets.halving l],rfl,Lengths.cons h₄ h₁ hf.right.1 hf.right.size_eq h₂
      (.nil _ _ _),?_,‖z-v‖,by linarith [norm_nonneg (z-v)],?_⟩
    · simp [roundCost,tickCost,Targets.halving,Targets.moves_length,h₁,h₄,div_eq_mul_inv]
    · have h := Balanced.cons (v := v) (j := j) (d := δ) (l := l) (c := g.c)
        (h₁.trans hm) hm' (norm_simplex hz.1 hz.lo) hz.lo h₃ h₅ (.nil _)
      simpa [invCost,h₁] using h
  | succ n ih =>
    have hδ := hr j (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have hu' : R k ≤ u+n := by omega
    have hu'' : R k ≤ u+n.succ := by omega
    have hT : 2*M k u ≤ M k (u+n.succ) := by
      rw [show u+n.succ=u+n+1 by omega,M_double hk hu']
      exact Nat.mul_le_mul_left _ (M_monotone hk hu n)
    rw [M_double hk hu''] at hf
    obtain ⟨m,hm,_⟩ := slots_even hk hd j
    have hm' : 56 ≤ (m:ℝ)*g.c := by
      have h := hg.slots j
      rw [hm,Nat.cast_mul,Nat.cast_ofNat] at h
      linarith
    have hr' : tick d k j (u+n.succ) ≤ 4*tick d k (j+1) (u+n) :=
      (tick_adjacent hk hd hu' j).2
    obtain ⟨l,w,a',hl,hdiff,hdisc,hw,hc,hw',hfit⟩ :=
      cut (hg.slots j) (tick_pos hk hu'' d j) (tick_slots hk hu'' d j) hT
        (last_tick hk hd hu j n.succ) hr' hz hv he hf
    rw [show j+n.succ=j+1+n by omega] at hfit
    obtain ⟨as,hs⟩ := ih (j := j+1)
      (fun i hi => hr i (by rw [mem_Ico] at *;omega)) hv (by rw [sub_self,norm_zero]; exact g.pos.le) hfit
    obtain ⟨F,hF,hbal⟩ := hs.balanced
    have h₁ : j+(n.succ+1) = j+1+(n+1) := by omega
    have h₂ : l.length*δ j ≤ Move.rate (g.c/8) := by
      rw [hδ,hl,mul_one_div]
      exact hg.charge j
    refine ⟨Targets.halving l::as,by simp [hs.length],Lengths.cons hδ hl hfit.left.1 hfit.left.size_eq
      hdiff hs.lengths,?_,‖w-v‖+F,?_,?_⟩
    · rw [roundCost,show (Targets.halving l).length = slots d k j by rw [Targets.halving,Targets.moves_length,hl],
        hδ,mul_one_div,hs.rounded]
      unfold tickCost
      rw [sum_eq_sum_Ico_succ_bot (show j < j+(n.succ+1) by omega),h₁]
    · rw [sub_self,norm_zero] at hF
      linarith
    · have h := Balanced.cons (hl.trans hm) hm' hw hc hdisc h₂ hbal
      unfold invCost
      rw [sum_eq_sum_Ico_succ_bot (show j < j+(n.succ+1) by omega),h₁]
      simpa only [hl,invCost] using h


end BorderRank.Steering.GoodPath.Shape
