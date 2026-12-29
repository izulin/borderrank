import BorderRank.SteeringMartingaleLengths

/-! # Exact divisibilities of adjacent meshes -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Finset
variable {d k j u n : ℕ}

def D (d k j : ℕ) := min (d+j) (R k)
def slots (d k j : ℕ) := mesh (D d k j)
def tick (d k j u : ℕ) := Clock.unit k (u+1) (D d k j)

theorem slots_double {m : ℕ} (hm : 10 ≤ m) : mesh (m+1) ≤ 2*mesh m := by
  have h₁ : (m+1)^6 ≤ 2*m^6 := by
    have h : 10*(m+1) ≤ 11*m := by omega
    have h' := Nat.pow_le_pow_left h 6
    rw [mul_pow,mul_pow] at h'
    omega
  have h₂ := h₁.trans (Nat.mul_le_mul_left 2 (mesh_ge m))
  unfold mesh at *
  rw [← pow_succ'] at h₂ ⊢
  exact Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h₂)

theorem slots_pos (d k j : ℕ) : 0 < slots d k j := by
  unfold slots mesh
  positivity

theorem tick_pos (hk : 200 ≤ k) (hu : R k ≤ u) (d j : ℕ) : 0 < tick d k j u :=
  unit_pos hk (min_le_right _ _) (by omega)

theorem tick_slots (hk : 200 ≤ k) (hu : R k ≤ u) (d j : ℕ) :
    slots d k j * tick d k j u = M k u := by
  have h := mesh_exact hk (show D d k j ≤ R k from min_le_right _ _) (by omega : R k ≤ u+1)
  rw [M_double hk hu,mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem slots_adjacent (hk : 200 ≤ k) (hd : 10 ≤ d) (j : ℕ) :
    slots d k j ∣ slots d k (j+1) ∧ slots d k (j+1) ≤ 2*slots d k j := by
  have hr := large hk
  have hlo : 10 ≤ D d k j := by unfold D; omega
  have h : D d k j ≤ D d k (j+1) := by unfold D; omega
  have hu : D d k (j+1) ≤ D d k j+1 := by unfold D; omega
  refine ⟨mesh_divides h,?_⟩
  rcases Nat.eq_or_lt_of_le h with h'|h'
  · unfold slots;rw [h'];omega
  · rw [slots,show D d k (j+1) = D d k j+1 by omega]
    exact slots_double hlo

theorem tick_adjacent (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u) (j : ℕ) :
    tick d k (j+1) u ∣ tick d k j (u+1) ∧ tick d k j (u+1) ≤ 4*tick d k (j+1) u := by
  obtain ⟨⟨z,hz⟩,hle⟩ := slots_adjacent hk hd j
  have h : tick d k j (u+1) = 2*z*tick d k (j+1) u := by
    apply Nat.eq_of_mul_eq_mul_left (slots_pos d k j)
    rw [tick_slots hk (by omega),M_double hk hu,← tick_slots hk hu d (j+1),hz]
    ring
  have hz' : z ≤ 2 := by
    rw [hz,mul_comm 2] at hle
    exact Nat.le_of_mul_le_mul_left hle (slots_pos _ _ _)
  rw [h]
  exact ⟨dvd_mul_left _ _,Nat.mul_le_mul_right _ (by omega)⟩

theorem last_tick (hk : 200 ≤ k) (hd : 10 ≤ d) (hu : R k ≤ u) (j n : ℕ) :
    tick d k (j+n) u ∣ tick d k j (u+n) := by
  induction n generalizing j with
  | zero => exact dvd_refl _
  | succ n ih =>
    rw [show j+n.succ=j+1+n by omega]
    exact dvd_trans (ih (j+1)) (tick_adjacent hk hd (by omega : R k ≤ u+n) j).1

theorem M_monotone (hk : 200 ≤ k) (hu : R k ≤ u) (n : ℕ) :
    M k u ≤ M k (u+n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [← Nat.add_assoc,M_double hk (by omega : R k ≤ u+n)];omega

theorem last_divides (hk : 200 ≤ k) (hu : R k ≤ u) (d j n : ℕ) :
    tick d k (j+n) u ∣ M k (u+n+1) - M k u := by
  have h : M k u ∣ M k (u+n+1) := by
    induction n with
    | zero => rw [M_double hk hu]; exact dvd_mul_left _ _
    | succ n ih => rw [M_double hk (by omega : R k ≤ u+n.succ)];exact dvd_mul_of_dvd_right ih _
  have h₀ : tick d k (j+n) u ∣ M k u :=
    ⟨slots d k (j+n),by rw [mul_comm,tick_slots hk hu]⟩
  exact Nat.dvd_sub (h₀.trans h) h₀

theorem slots_even (hk : 200 ≤ k) (hd : 10 ≤ d) (j : ℕ) :
    ∃ m : ℕ, slots d k j = 2*m ∧ 56 ≤ (m:ℝ)*(1/6) := by
  have hr := large hk
  have h₀ : 10 ≤ D d k j := by unfold D;omega
  have h₁ := (Nat.pow_le_pow_left h₀ 6).trans (mesh_ge _)
  have hp : 0 < Nat.clog 2 (D d k j ^ 6) := by
    by_contra! he
    unfold mesh at h₁
    rw [Nat.eq_zero_of_le_zero he] at h₁
    norm_num at h₁
  unfold slots
  obtain ⟨m,hm⟩ : 2 ∣ mesh (D d k j) := dvd_pow_self _ hp.ne'
  refine ⟨m,hm,?_⟩
  have h₂ : (336:ℝ) ≤ m := by exact_mod_cast (show 336 ≤ m by omega)
  linarith

end BorderRank.Steering.GoodPath
