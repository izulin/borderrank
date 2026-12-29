import BorderRank.SteeringMartingaleShapeAssemble

/-! # Common phase endpoints at arbitrary fixed shape -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Finset Real
set_option maxHeartbeats 650000

def Narrow (g : Direction) (k u : ℕ) (a : Sizes) : Prop :=
  Profile (M k u) a ∧ ∀ i, (a i:ℝ) ≤ (g.z i+1/(16*(R k:ℝ)^4))*M k u

def Fresh (g : Direction) (k u : ℕ) (b : Sizes) : Prop :=
  Narrow g k u b ∧ (∀ i, g.z i * M k u ≤ b i + (2:ℝ)) ∧ ∀ i, 1 ≤ g.z i * R k

variable {g : Direction} {d k u n j : ℕ} {a b : Sizes}

theorem fresh_exists (hg : Large g d k) (hu : R k ≤ u) : ∃ b, Fresh g k u b := by
  have hk := hg.scale
  let m := M k u
  let t := fun i => ((m:ℝ)+1)*g.z i
  obtain ⟨b,hb,he⟩ := Targets.round (v := t) (n := m+1)
    (fun i => mul_nonneg (by positivity) (g.positive i).le)
    (by unfold t;rw [← mul_sum,g.total,mul_one,Nat.cast_succ])
  have hl : (R k:ℝ)^6 ≤ m := M_lower hk hu
  have h₀ := R_lower hk
  have hp : 0 < (R k:ℝ) := by linarith
  have hm : (R k:ℝ) ≤ m := (le_self_pow₀ (by linarith) (by decide)).trans hl
  have hu' : 3 ≤ (1:ℝ)/(16*(R k:ℝ)^4)*m := by
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right
      (show (48:ℝ) ≤ (R k:ℝ)^2 by nlinarith) (show 0 ≤ (R k:ℝ)^4 by positivity)]
  have hb' (i : Fin 3) : 112 ≤ g.z i * R k := by
    linarith only [hg.stage,mul_le_mul_of_nonneg_right (g.lower i) hp.le]
  refine ⟨b,⟨⟨?_,hb⟩,?_⟩,?_,fun i => le_trans (by norm_num) (hb' i)⟩
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    exact_mod_cast (show (0:ℝ) < b i by
      linarith only [hi,hb' i,mul_le_mul_of_nonneg_left hm (g.positive i).le,g.positive i])
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    change (b i:ℝ) ≤ (g.z i+1/(16*(R k:ℝ)^4))*m
    linarith only [hi,g.upper i,hu']
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    change g.z i*(m:ℝ) ≤ b i + (2:ℝ)
    linarith only [hi,g.positive i]

theorem base_profile (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u)
    (hn : duration k ≤ n+1) (hb : Narrow g k u b) (j : ℕ) :
    ∃ a, Narrow g k (u+n+1) a ∧
      Fits (tick d k (j+n) u) (tick d k j (u+n))
        (M k (u+n+1)) (M k u) g.z a b := by
  let f := tick d k (j+n) u
  let p := tick d k j (u+n)
  let H := M k (u+n+1)
  let T := M k u
  have hf : 0 < f := tick_pos hk hu d (j+n)
  have hf' : f ≤ p := Nat.le_of_dvd (tick_pos hk (by omega : R k ≤ u+n) _ _)
    (last_tick hk hd hu j n)
  have hT : 2*T ≤ H := by
    unfold H T
    rw [M_double hk (by omega : R k ≤ u+n)]
    exact Nat.mul_le_mul_left _ (M_monotone hk hu n)
  obtain ⟨m,hm⟩ : f ∣ H-T := last_divides hk hu d j n
  have hsum : H = T+f*m := by omega
  obtain ⟨c,hc,he⟩ := Targets.round (v := fun i => (m:ℝ)*g.z i) (n := m)
    (fun i => mul_nonneg (by positivity) (g.positive i).le) (by rw [← mul_sum,g.total,mul_one])
  let a : Sizes := fun i => b i + f*c i
  have hprofile : Profile H a := by
    refine ⟨fun i => (hb.1.1 i).trans_le (Nat.le_add_right _ _),?_⟩
    unfold a
    rw [sum_add_distrib,← mul_sum,hc,hb.1.2]
    unfold T at hsum
    omega
  have hnear (i : Fin 3) : |(a i:ℝ) - b i - ((H:ℝ)-T)*(g.z i)| ≤ 2*f := by
    dsimp only [a]
    rw [hsum]
    push_cast
    have h₁ := abs_le.mp (he i)
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg (α := ℝ) f),
      mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg (α := ℝ) f)]
  refine ⟨a,⟨hprofile,?_⟩,⟨hprofile,hb.1,fun i => ⟨c i,rfl⟩,?_⟩⟩
  · intro i
    change (a i:ℝ) ≤ (g.z i+1/(16*(R k:ℝ)^4))*H
    have h₁ : 2*(f:ℝ) ≤ 1/(16*(R k:ℝ)^4)*T := end_slack hk hd hu hn j
    have h₂ : (b i:ℝ) ≤ (g.z i+1/(16*(R k:ℝ)^4))*T := hb.2 i
    have h₃ : (2:ℝ)*T ≤ H := by exact_mod_cast hT
    linarith only [abs_le.mp (hnear i),h₁,h₂,mul_le_mul_of_nonneg_left h₃
      (show (0:ℝ) ≤ 1/(16*(R k:ℝ)^4) by positivity)]
  · intro i
    apply (hnear i).trans
    change 2*(f:ℝ) ≤ 8*p
    linarith [show (f:ℝ) ≤ p by exact_mod_cast hf',Nat.cast_nonneg (α := ℝ) f]


end BorderRank.Steering.GoodPath.Shape
