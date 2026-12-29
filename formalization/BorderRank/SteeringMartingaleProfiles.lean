import BorderRank.SteeringMartingaleAssemble

/-! # Common phase endpoints and the slack at stage changes -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Finset
set_option maxHeartbeats 650000

abbrev thirds : Triple := fun _ => 1/3

theorem thirds_total : total thirds = 1 := by norm_num [total,thirds]
theorem thirds_interior : Interior thirds := by
  constructor
  · rw [Fin.sum_univ_three];exact thirds_total
  · intro i;norm_num [thirds]

def Narrow (k u : ℕ) (a : Sizes) : Prop :=
  Profile (M k u) a ∧ ∀ i, (a i:ℝ) ≤ (1/3+1/(16*(R k:ℝ)^4))*M k u

def Fresh (k u : ℕ) (b : Sizes) : Prop :=
  Narrow k u b ∧ ∀ i, (1:ℝ)/3*M k u ≤ b i + (2:ℝ)

variable {d k u n j : ℕ} {a b : Sizes}

theorem R_lower (hk : 200 ≤ k) : (2000000:ℝ) ≤ R k := by
  exact_mod_cast (show 2000000 ≤ R k by have := large hk;omega)

theorem M_lower (hk : 200 ≤ k) (hu : R k ≤ u) : (R k:ℝ)^6 ≤ M k u := by
  have h : (R k)^6 ≤ M k u := by
    apply le_trans (mesh_ge (R k))
    rw [← tick_slots hk hu (R k) 0]
    have he : slots (R k) k 0 = mesh (R k) := by simp [slots,D]
    rw [← he]
    exact Nat.le_mul_of_pos_right _ (tick_pos hk hu _ _)
  exact_mod_cast h

theorem fresh_exists (hk : 200 ≤ k) (hu : R k ≤ u) : ∃ b, Fresh k u b := by
  let m := M k u
  let t := fun _ : Fin 3 => ((m:ℝ)+1)/3
  obtain ⟨b,hb,he⟩ := Targets.round (v := t) (n := m+1)
    (fun i => by unfold t;positivity) (by rw [Fin.sum_univ_three,Nat.cast_succ];unfold t;ring)
  have hl : (R k:ℝ)^6 ≤ m := M_lower hk hu
  have h₀ := R_lower hk
  have hp : 0 < (R k:ℝ) := by linarith
  have hm : 10 ≤ (m:ℝ) := by
    apply le_trans _ hl
    exact (show (10:ℝ) ≤ R k by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have hu' : 3 ≤ (1:ℝ)/(16*(R k:ℝ)^4)*m := by
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right
      (show (48:ℝ) ≤ (R k:ℝ)^2 by nlinarith) (show 0 ≤ (R k:ℝ)^4 by positivity)]
  refine ⟨b,⟨⟨?_,hb⟩,?_⟩,?_⟩
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    exact_mod_cast (show (0:ℝ) < b i by linarith)
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    change (b i:ℝ) ≤ (1/3+1/(16*(R k:ℝ)^4))*m
    linarith
  · intro i
    have hi := abs_le.mp (he i)
    unfold t at hi
    change 1/3*(m:ℝ) ≤ b i + (2:ℝ)
    linarith

theorem end_mesh_large (hk : 200 ≤ k) (hd : 10 ≤ d) (hn : duration k ≤ n+1) (j : ℕ) :
    32*(R k)^4 ≤ slots d k (j+n) := by
  have h₁ : 512 ≤ duration k := by
    unfold duration
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 9 ≤ 4*k/5 by omega)
  have h₂ : duration k ≤ D d k (j+n) := by
    unfold D
    exact le_min (by omega) (dur_le _)
  apply le_trans _ ((Nat.pow_le_pow_left h₂ 6).trans (mesh_ge _))
  have h₄ := (duration_bounds k).2
  have h₅ : (R k)^4 ≤ 16 * (duration k)^5 := h₄
  rw [pow_succ (duration k) 5]
  linarith only [h₅,Nat.mul_le_mul_left (duration k ^ 5) h₁]

theorem end_slack (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u)
    (hn : duration k ≤ n+1) (j : ℕ) :
    2*(tick d k (j+n) u:ℝ) ≤ 1/(16*(R k:ℝ)^4)*M k u := by
  have hp : 0 < (R k:ℝ) := by unfold R;positivity
  rw [← tick_slots hk hu d (j+n),Nat.cast_mul,← mul_assoc (1/(16*(R k:ℝ)^4))]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  field_simp
  linarith only [show (32:ℝ)*(R k:ℝ)^4 ≤ slots d k (j+n) by
    exact_mod_cast end_mesh_large hk hd hn j]

theorem base_profile (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u)
    (hn : duration k ≤ n+1) (hb : Narrow k u b) (j : ℕ) :
    ∃ a, Narrow k (u+n+1) a ∧
      Fits (tick d k (j+n) u) (tick d k j (u+n))
        (M k (u+n+1)) (M k u) thirds a b := by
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
  obtain ⟨c,hc,he⟩ := Targets.round (v := fun _ => (m:ℝ)/3) (n := m)
    (fun _ => by positivity) (by rw [Fin.sum_univ_three];ring)
  let a : Sizes := fun i => b i + f*c i
  have hprofile : Profile H a := by
    refine ⟨fun i => (hb.1.1 i).trans_le (Nat.le_add_right _ _),?_⟩
    unfold a
    rw [sum_add_distrib,← mul_sum,hc,hb.1.2]
    unfold T at hsum
    omega
  have hnear (i : Fin 3) : |(a i:ℝ) - b i - ((H:ℝ)-T)*(1/3)| ≤ 2*f := by
    dsimp only [a]
    rw [hsum]
    push_cast
    have h₁ := abs_le.mp (he i)
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg (α := ℝ) f),
      mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg (α := ℝ) f)]
  refine ⟨a,⟨hprofile,?_⟩,⟨hprofile,hb.1,fun i => ⟨c i,rfl⟩,?_⟩⟩
  · intro i
    change (a i:ℝ) ≤ (1/3+1/(16*(R k:ℝ)^4))*H
    have h₁ : 2*(f:ℝ) ≤ 1/(16*(R k:ℝ)^4)*T := end_slack hk hd hu hn j
    have h₂ : (b i:ℝ) ≤ (1/3+1/(16*(R k:ℝ)^4))*T := hb.2 i
    have h₃ : (2:ℝ)*T ≤ H := by exact_mod_cast hT
    linarith only [abs_le.mp (hnear i),h₁,h₂,mul_le_mul_of_nonneg_left h₃
      (show (0:ℝ) ≤ 1/(16*(R k:ℝ)^4) by positivity)]
  · intro i
    apply (hnear i).trans
    change 2*(f:ℝ) ≤ 8*p
    linarith [show (f:ℝ) ≤ p by exact_mod_cast hf',Nat.cast_nonneg (α := ℝ) f]

end BorderRank.Steering.GoodPath
