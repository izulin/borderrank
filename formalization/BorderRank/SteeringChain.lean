import BorderRank.SteeringLayer

/-!
Compose the whole tensor construction. Each layer gets a bounded
rounding charge. Simultaneous processing bounds the total loss by a
sum over layers independently of the number of paths reaching them.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Layer
open ThinMatmul.Border Real
universe u
variable {F : Type u} [Field F] {A B L L' : Layer} {C N : ℕ} {S : ℝ}

def Covered (L : Layer) (C : ℕ) : Prop :=
  ∃ c d : Triple, ∀ x, 0 < L.chance x →
    Position.grid (2*L.R) C c x.1 ∧ Position.grid (2*L.R) C d x.2

inductive Jump (L L' : Layer) : Prop where
  | step {D p r : ℕ} : MoveConditions L L' D p r → Jump L L'
  | reduce {M : ℕ} {Λ : ℝ} : ScaleConditions L L' M Λ → Jump L L'
  | double : DoubleConditions L L' → Jump L L'

def unitCost (C : ℕ) (S : ℝ) : ℝ :=
  9 * (2*(C:ℝ)+3)^6 * 2^84 * 2 * 2^1000 * exp S

def due (L : Layer) (C : ℕ) (S : ℝ) := unitCost C S/(L.R:ℝ)^816

theorem Jump.size (h : Jump L L') : L.R ≤ 2*L'.R := by
  cases h with
  | step h => rw [h.stage]; omega
  | reduce h => exact h.stage.le
  | double h => rw [h.stage]; omega

theorem Jump.work [Infinite F] (h : Jump L L') :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2*(L.R:ℝ)^100*L'.price ∧
      ∀ x, 0 < L.score x →
        Stock.convert (tensor F L x) (tensor F L') (L.score x) L'.score e := by
  have hp := L'.price_pos
  cases h with
  | @step D p r h =>
    refine ⟨_,by positivity,?_,h.work⟩
    have hr : (1:ℝ) ≤ L.R := by exact_mod_cast L.positive
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg D) (by exact_mod_cast h.hi : (D:ℝ) ≤ L.R) 60
    have h₂ := h₁.trans (pow_le_pow_right₀ hr (by decide : 60 ≤ 100))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hp.le
  | reduce h => exact ⟨_,by positivity,le_rfl,h.work⟩
  | double h => exact ⟨_,le_rfl,by positivity,h.work⟩

theorem estimate {n : ℕ} {e : ℝ}
    (h : Jump L L') (hS : L'.σ ≤ S)
    (hn : n ≤ 9*(2*C+3)^6*(2*L.R)^84)
    (he : 0 ≤ e) (hu : e ≤ 2*(L.R:ℝ)^100*L'.price) :
    (n:ℝ)*e ≤ due L C S := by
  have hs := exp_monotone hS
  have hr := L.positive
  have hr' := L'.positive
  have hb : (L.R:ℝ) ≤ 2*L'.R := by exact_mod_cast h.size
  have hcost : L'.price ≤ 2^1000*exp S/(L.R:ℝ)^1000 := by
    unfold price
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul hs (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
      (exp_pos _).le).trans
    rw [mul_pow]
    exact le_of_eq (by ac_rfl)
  have h₁ : (n:ℝ) ≤ 9*(2*(C:ℝ)+3)^6*(2*(L.R:ℝ))^84 := by exact_mod_cast hn
  apply (mul_le_mul h₁ (hu.trans (mul_le_mul_of_nonneg_left hcost (by positivity))) he
    (by positivity)).trans
  unfold due unitCost
  rw [mul_pow (2:ℝ) (L.R:ℝ)]
  exact le_of_eq (by field_simp)

theorem backward [Infinite F] {ok : Tensor F → Prop} {b : ℝ}
    (h : Jump L L') (cov : L.Covered C) (hS : L'.σ ≤ S)
    (paid : Stock.pays (tensor F L') L'.score b ok) :
    Stock.pays (tensor F L) L.score (b+due L C S) ok := by
  obtain ⟨c,d,grid⟩ := cov
  obtain ⟨states,size,all⟩ := Position.cover
    (by have := L.positive; omega : 1 ≤ 2*L.R) C c d
  obtain ⟨e,he,hu,work⟩ := h.work (F:=F)
  apply Stock.backward paid states _ work he (add_le_add le_rfl (estimate h hS size he hu))
  intro x hx
  exact all _ _ (grid x (scored hx)).1 (grid x (scored hx)).2

def End (F : Type u) [Field F] (L : Layer) (T : Tensor F) :=
  ∃ x, 0 < L.chance x ∧ tensor F L x = T

theorem multiple [Infinite F] (L : ℕ → Layer) (N C : ℕ) (S : ℝ)
    (run : ∀ i < N, Jump (L i) (L (i+1)))
    (cov : ∀ i < N, (L i).Covered C)
    (hS : ∀ i < N, (L (i+1)).σ ≤ S) :
    Stock.pays (tensor F (L 0)) (L 0).score
      (∑ i ∈ Finset.range N, due (L i) C S) (End F (L N)) := by
  suffices ∀ d i : ℕ, i+d=N → Stock.pays (tensor F (L i)) (L i).score
      (∑ j ∈ Finset.Ico i N, due (L j) C S) (End F (L N)) by
    simpa [Nat.Ico_zero_eq_range] using this N 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst i
    rw [Finset.Ico_self,Finset.sum_empty]
    exact Stock.terminal (fun x h => ⟨x,scored h,rfl⟩)
  | succ d ih =>
    intro i hi
    have hlt : i < N := by omega
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_Ico.mpr ⟨le_rfl,hlt⟩)]
    rw [show Finset.Ico i N \ {i} = Finset.Ico (i+1) N by
      ext j; simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_Ico]; omega, add_comm]
    exact backward (run i hlt) (cov i hlt) (hS i hlt) (ih (i+1) (by omega))

theorem survivor (F : Type u) [Field F] [Infinite F] (L : ℕ → Layer) (N C : ℕ) (S : ℝ)
    (run : ∀ i < N, Jump (L i) (L (i+1)))
    (cov : ∀ i < N, (L i).Covered C)
    (hS : ∀ i < N, (L (i+1)).σ ≤ S)
    (x : Live) (m : ℕ)
    (cost : (∑ i ∈ Finset.range N, due (L i) C S) < m*(L 0).score x) :
    ∃ y, 0 < (L N).chance y ∧ Deg (copies m (tensor F (L 0) x)) (tensor F (L N) y) := by
  obtain ⟨T,⟨y,hy,rfl⟩,d⟩ := Stock.start (multiple (F:=F) L N C S run cov hS) x m cost
  exact ⟨y,hy,d⟩

end BorderRank.Steering.Layer
