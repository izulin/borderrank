import BorderRank.SteeringMartingaleDrift

/-! # Favorable paths for the finite, rounded polynomial split -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Real Phase Targets Finset

/-- A phase of halving lists. The two costs are respectively the total
inverse mesh count and the total deviation from the fixed bias. -/
inductive Balanced (c : ℝ) (d : ℕ → ℝ) (v : Triple) : ℕ → Lists → ℝ → ℝ → Prop where
  | nil (j : ℕ) : Balanced c d v j [] 0 0
  | cons {j k : ℕ} {l : Plan} {w : Triple} {as : Lists} {E F : ℝ}
    (hl : l.length = 2*k) (hk : 56 ≤ (k:ℝ)*c)
    (hw : ‖w‖ ≤ 1) (hc : ∀ i, c ≤ w i) (hp : Discrepancy l w 14)
    (hr : l.length*d j ≤ Move.rate (c/8))
    (tail : Balanced c d v (j+1) as E F) :
    Balanced c d v j (halving l::as) (1/l.length+E) (‖w-v‖+F)

variable {N j : ℕ} {z v : Triple} {as : Lists}
  {E F L C a c δ B : ℝ} {r ε ℓ d : ℕ → ℝ}

theorem Balanced.properties (h : Balanced c d v j as E F)
    (hc : 0 < c) (hd : ∀ j, 0 < d j) (hv : ‖v‖ ≤ 1) (b : ℕ) :
    Move.duration as.flatten = as.length*log 2 ∧
    Move.meshCost as.flatten ≤ E ∧
    Move.Reliable v as.flatten (2*E+F) ∧
    Wire (roundedKernel d) (Move.rate (c/8)/2) b j as := by
  have hm (l r : List Move) : Move.meshCost (l++r) = Move.meshCost l + Move.meshCost r := by
    induction l <;> simp [Move.meshCost, *,add_assoc]
  induction h with
  | nil j =>
    refine ⟨by simp [Move.duration],le_rfl,?_,trivial⟩
    intro t x
    simp [Move.walk,Move.duration,Law.Budget,Law.expect]
  | @cons j k l w as E F hl hk hw hc' hp hr tail ih =>
    obtain ⟨ht,hm',hrel,hwire⟩ := ih
    have hn : 1 ≤ l.length := by
      have h₁ : k ≠ 0 := by intro h;subst k;norm_num at hk
      omega
    rw [List.flatten_cons,List.length_cons,Nat.cast_succ,Move.duration_append,
      duration_halving hn,ht,hm]
    refine ⟨by ring,add_le_add (mesh_halving hn) hm',?_,?_,hwire⟩
    · convert (reliable_halving hv hw hn hp).append hrel using 1
      ring
    · intro x
      apply wire_drift
      obtain ⟨a,b,he,ha,hb⟩ := halving_occupancy hl hp hc' hk
      unfold roundedKernel
      rw [he]
      have h₁ : Move.duration (a++b) = log 2 := he ▸ duration_halving hn
      have h₂ : (a++b).length*d j ≤ Move.rate (c/8) := by
        rw [← he,halving,moves_length]
        exact hr
      exact Move.rounded_discount (by positivity) (hd j) h₁ ha hb h₂ x

/-- Finite data needed at a phase entrance. All are deterministic tests
on the number, sizes, and targets of the integer splits. -/
def Planned (S : Schedule) (d r ε ℓ : ℕ → ℝ) (z : Triple) (c : ℝ) (j : ℕ) (x : Position) :=
  let as := S.plan j x
  let v := z+Move.bias z (r j^5) x
  S.first j + as.length = S.first (j+1) ∧
  as.length * log 2 = r j^5-r (j+1)^5 ∧
  ‖v‖ ≤ 1 ∧ roundCost d (S.first j) as ≤ ℓ j ∧
  ∃ E F, E ≤ ε j ∧ F ≤ 2/r (j+1)^2 ∧ Balanced c d v (S.first j) as E F

theorem favorable {S : Schedule}
    (hK : S.K = roundedKernel d) (hd : ∀ j, 0 < d j)
    (hκ : S.κ = Move.rate (c/8)/2) (hc : 0 < c)
    (hz : ∀ i, 0 < z i) (ht : total z = 1) (hp : ∀ i, 0 ≤ prices z i)
    (haccept : S.accept = check z r B a δ)
    (hr : ∀ j ≤ N, 0 < r j) (hs : ∀ j < N, Step L (r j) (r (j+1)))
    (hL : 0 < L) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hε : ∀ j < N, 0 ≤ ℓ j ∧ ℓ j ≤ ε j)
    (he : (∑ j ∈ range N, ε j) ≤ E)
    (hE : 0 ≤ E) (hC : C = Move.phaseConstant z L E)
    (hplan : ∀ j < N, ∀ x, S.accept j x → Planned S d r ε ℓ z c j x)
    (hscale : 8*(19*C+2*L^2)*(160*L) ≤ r N)
    (hweight : 48*C*δ*L ≤ 1)
    (hprice : 16 * (Move.residualScale z*E) ≤ B)
    (hloss : allowance z E * (∑ j ∈ range N, ℓ j) ≤ 1/8)
    (x : Position) (hx : V z r B a δ 0 x ≤ 1/8)
    (hwire : wireCharge S.κ S.d (S.first 0) x ≤ 1/8) :
    1/4 ≤ value S N 0 x := by
  have hκ' : 0 ≤ S.κ := by
    rw [hκ]
    exact div_nonneg (Move.rate_pos (by positivity)).le (by norm_num)
  have hC' : 0 ≤ C := by
    rw [hC]
    exact Move.constant_nonneg (norm_nonneg _) (Move.deviationBound_nonneg z hL.le E)
      (Move.residualBound_nonneg z hL.le hE) hL.le
  have he' (j : ℕ) (hj : j < N) : 0 ≤ ε j := (hε j hj).1.trans (hε j hj).2
  apply quarter (loss := fun j => allowance z E * ℓ j)
    (ε := fun j => Move.residualScale z * ε j)
    hr hs hC' hL hB ha hδ hδ' hκ'
    (fun j hj => mul_nonneg (Move.residualScale_nonneg _) (he' j hj))
    (fun j hj => mul_nonneg (allowance_nonneg _ hE) (hε j hj).1)
    haccept (fun j hj y hy => (hplan j hj y hy).1) _ _ hscale hweight _ _ x hx hwire
  · intro j hj y hy
    obtain ⟨_,_,hv,_,_,_,_,_,h⟩ := hplan j hj y hy
    rw [hK,hκ]
    exact (h.properties hc hd hv S.d).2.2.2
  · intro j hj y hy
    obtain ⟨_,hclock,hv,hrnd,E',F',h₁,h₂,h⟩ := hplan j hj y hy
    obtain ⟨h₃,h₄,h₅,_⟩ := h.properties hc hd hv S.d
    rw [haccept] at hy
    have h₆ : ε j ≤ E := (single_le_sum (f := ε)
      (fun i hi => he' i (mem_range.mp hi)) (mem_range.mpr hj)).trans he
    rw [hC]
    apply phase_step hd hK hL.le (hs j hj) hB ha hδ hδ' hz ht hp hy
      (h₃.trans hclock) (he' j hj) h₆ (h₄.trans h₁) _ hrnd (hε j hj).2
    intro t u
    exact (h₅ t u).mono (fun _ => le_rfl) (by linarith)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (Move.residualScale_nonneg _)) (by norm_num)).trans hprice
  · rwa [← mul_sum]

end BorderRank.Steering.GoodPath
