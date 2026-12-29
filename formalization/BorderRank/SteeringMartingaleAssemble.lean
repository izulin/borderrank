import BorderRank.SteeringMartingaleCuts

/-! # Assemble all halvings of a phase with common starting and ending profiles -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Real Finset Targets

def invCost (d k j n : ℕ) :=
  ∑ i ∈ Ico j (j+n), (1:ℝ) / slots d k i

def tickCost (d k j n : ℕ) :=
  ∑ i ∈ Ico j (j+n), (slots d k i:ℝ) / (R k:ℝ)^13

structure Realized (δ : ℕ → ℝ) (d k j u n : ℕ) (a b : Sizes) (z v : Triple) (as : Lists) :
    Prop where
  length : as.length = n
  lengths : Lengths δ d k j u as a b
  rounded : roundCost δ j as = tickCost d k j n
  balanced : ∃ F, F ≤ 2*‖z-v‖ ∧ Balanced (1/6) δ v j as (invCost d k j n) F

variable {d k j u n : ℕ} {a b : Sizes} {z v : Triple} {δ : ℕ → ℝ}

theorem rate_lower : (1:ℝ)/4800 ≤ Move.rate (1/6/8) := by
  have h : exp (-2*(1/6/8)) ≤ (24:ℝ)/25 := by
    rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (2*(1/6/8))]
  unfold Move.rate
  linarith

theorem tickCost_small (hk : 200 ≤ k) (hd : 10 ≤ d) (j : ℕ) :
    (slots d k j:ℝ)/(R k:ℝ)^13 ≤ Move.rate (1/6/8) := by
  have hr := large hk
  have hr₀ : (9600:ℝ) ≤ R k := by exact_mod_cast (show 9600 ≤ R k by omega)
  have hp : (0:ℝ) < R k := by linarith
  have h₁ : 10 ≤ D d k j := by unfold D;omega
  have h₂ : (slots d k j:ℝ) ≤ 2*(R k:ℝ)^6 := by
    exact_mod_cast (mesh_le h₁).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (min_le_right _ _) 6))
  apply le_trans _ rate_lower
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have hl : (9600:ℝ) ≤ (R k:ℝ)^7 := hr₀.trans (le_self_pow₀ (by linarith) (by decide))
  linarith only [h₂,mul_le_mul_of_nonneg_right hl (show 0 ≤ (R k:ℝ)^6 by positivity)]

theorem assemble (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u)
    (hr : ∀ i ∈ Ico j (j+(n+1)), δ i = 1/(R k:ℝ)^13)
    (hz : Interior z) (hv : Interior v) (he : ‖z-v‖ ≤ 1/12)
    (hf : Fits (tick d k (j+n) u) (tick d k j (u+n)) (M k (u+n+1)) (M k u) z a b) :
    ∃ as, Realized δ d k j (u+n+1) (n+1) a b z v as := by
  induction n generalizing j z a with
  | zero =>
    obtain ⟨m,hm,hm'⟩ := slots_even hk hd j
    have hl : 1 ≤ slots d k j := slots_pos _ _ _
    rw [Nat.add_zero, Nat.add_zero,M_double hk hu] at hf
    obtain ⟨l,h₁,h₂,h₃⟩ := last hl (tick_pos hk hu d j) (tick_slots hk hu d j) hf
    have h₄ := hr j (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have h₅ : l.length*δ j ≤ Move.rate (1/6/8) := by
      rw [h₄,h₁,mul_one_div]
      exact tickCost_small hk hd j
    refine ⟨[halving l],rfl,Lengths.cons h₄ h₁ hf.right.1 hf.right.size_eq h₂
      (.nil _ _ _),?_,‖z-v‖,by linarith [norm_nonneg (z-v)],?_⟩
    · simp [roundCost,tickCost,halving,moves_length,h₁,h₄,div_eq_mul_inv]
    · have h := Balanced.cons (v := v) (j := j) (d := δ) (l := l) (c := 1/6)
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
    obtain ⟨m,hm,hm'⟩ := slots_even hk hd j
    have hm₀ : 672 ≤ slots d k j := by
      have hm'' : (336:ℝ) ≤ m := by linarith
      rw [hm]
      have : 336 ≤ m := by exact_mod_cast hm''
      omega
    have hr' : tick d k j (u+n.succ) ≤ 4*tick d k (j+1) (u+n) :=
      (tick_adjacent hk hd hu' j).2
    obtain ⟨l,w,a',hl,hdiff,hdisc,hw,hc,hw',hfit⟩ :=
      cut hm₀ (tick_pos hk hu'' d j) (tick_slots hk hu'' d j) hT
        (last_tick hk hd hu j n.succ) hr' hz hv he hf
    rw [show j+n.succ=j+1+n by omega] at hfit
    obtain ⟨as,hs⟩ := ih (j := j+1)
      (fun i hi => hr i (by rw [mem_Ico] at *;omega)) hv (by simp) hfit
    obtain ⟨F,hF,hbal⟩ := hs.balanced
    have h₁ : j+(n.succ+1) = j+1+(n+1) := by omega
    have h₂ : l.length*δ j ≤ Move.rate (1/6/8) := by
      rw [hδ,hl,mul_one_div]
      exact tickCost_small hk hd j
    refine ⟨halving l::as,by simp [hs.length],Lengths.cons hδ hl hfit.left.1 hfit.left.size_eq
      hdiff hs.lengths,?_,‖w-v‖+F,?_,?_⟩
    · rw [roundCost,show (halving l).length = slots d k j by rw [halving,moves_length,hl],
        hδ,mul_one_div,hs.rounded]
      unfold tickCost
      rw [sum_eq_sum_Ico_succ_bot (show j < j+(n.succ+1) by omega),h₁]
    · rw [sub_self,norm_zero] at hF
      linarith
    · have h := Balanced.cons (hl.trans hm) hm' hw hc hdisc h₂ hbal
      unfold invCost
      rw [sum_eq_sum_Ico_succ_bot (show j < j+(n.succ+1) by omega),h₁]
      simpa only [hl,invCost] using h

end BorderRank.Steering.GoodPath
