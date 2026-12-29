import BorderRank.TripodStep
import BorderRank.TripodWidthArms

/-! Appendix G. The local counting estimate for any real family of
middle exponents in a window of width twice the inverse square root
of log N. All rounding of the integer side lengths is explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {N : ℕ} {γ β M : ℝ}

theorem width_price (g : 1/2 < γ) (s : Contact K (widthArms g))
    (p : 2 ≤ N) (hb : 1/2 ≤ β) (near : |β-γ| ≤ 1/√(log N)) :
    (N:ℝ)^((1+2*β)^2/(4*β)) ≤ exp 2 * s.f (mm K N N ⌈(N:ℝ)^β⌉₊) := by
  have pn : 1 < (N:ℝ) := by exact_mod_cast p
  have np : 0 < N := by omega
  have nl := log_pos pn
  have pc : 0 < ⌈(N:ℝ)^β⌉₊ := by positivity
  have pp := s.mm_pos np np pc
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),log_mul (by positivity) pp.ne',log_exp,contact_formula s np np pc]
  obtain ⟨a,b,_⟩ := width_rates g
  have w := (rounded_log pn (show 0 ≤ β by linarith)).1
  have c := close_sq nl near
  have t := mul_le_mul_of_nonneg_right (tangent g hb) nl.le
  rw [← a,← b] at t
  linarith only [c,t,mul_le_mul_of_nonneg_left w (widthArms g).Ypos.le,
    mul_le_mul_of_nonneg_left w (widthArms g).Zpos.le]

def stride (M : ℝ) := 1+8*M^5*log 16

theorem width_increment {β' : ℝ} (g : 1/2 < γ) (p : 2 ≤ N) (m : 2 ≤ M)
    (both : γ ∈ Set.Icc (1/2+1/M) M) (hb : 0 ≤ β) (hb' : 0 ≤ β')
    (d : stride M / log N ≤ β-β') :
    let a := log (⌈(N:ℝ)^β⌉₊:ℝ)
    let b := log (⌈(N:ℝ)^β'⌉₊:ℝ)
    let h := widthArms g
    b ≤ a ∧ log 16 ≤ (1-(h.Y+h.Z))*h.Y*(a-b) ∧
      log 16 ≤ (1-(h.Y+h.Z))*h.Z*(a-b) := by
  have pn : 1 < (N:ℝ) := by exact_mod_cast p
  have e := (div_le_iff₀ (log_pos pn)).mp d
  unfold stride at e
  have mp : 0 < M := by linarith
  have lp : 0 < log 16 := log_pos (by norm_num)
  have low : 8*M^5*log 16 ≤ log (⌈(N:ℝ)^β⌉₊:ℝ) - log (⌈(N:ℝ)^β'⌉₊:ℝ) := by
    linarith only [e,(rounded_log pn hb).1,(rounded_log pn hb').2]
  have order := (show 0 ≤ 8*M^5*log 16 by positivity).trans low
  let h := widthArms g
  have budget : log 16 ≤ (1-(h.Y+h.Z))*h.Y *
      (log (⌈(N:ℝ)^β⌉₊:ℝ)-log (⌈(N:ℝ)^β'⌉₊:ℝ)) := by
    calc
      _ = 1/(8*M^5)*(8*M^5*log 16) := by field_simp
      _ ≤ _ := mul_le_mul (width_slack g m both) low (by positivity)
        ((show 0 ≤ 1/(8*M^5) by positivity).trans (width_slack g m both))
  exact ⟨sub_nonneg.mp order,budget,budget⟩

theorem width_local (M : ℝ) (hM : 2 ≤ M) :
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
      ∀ (N : ℕ) (γ F : ℝ) {n : ℕ} (β : Fin n → ℝ),
      2 ≤ N → γ ∈ Set.Icc (1/2 + 1/M) M →
      (∀ i, β i ∈ Set.Icc (1/2+1/M) M) →
      (∀ i, |β i-γ| ≤ 1/√(log N)) →
      (∀ i j, i.val=j.val+1 → L/log N ≤ β i-β j) →
      0 ≤ F →
      (∀ i, (br (mm K N N ⌈(N:ℝ)^(β i)⌉₊) : ℝ) ≤ (N:ℝ)^((1+2*β i)^2/(4*β i)) * F) →
      (n:ℝ) ≤ C*F := by
  have mp : 0 < M := by linarith
  have lp : 0 < log 16 := log_pos (by norm_num)
  refine ⟨stride M,4*exp 2,by unfold stride; positivity,by positivity,?_⟩
  intro K _ _ G N γ F n β p both good near gap pf rank
  have g : 1/2 < γ := (lt_add_of_pos_right _ (by positivity)).trans_le both.1
  let s := G.point (widthArms g)
  let w (i : Fin n) := ⌈(N:ℝ)^(β i)⌉₊
  let T (i : Fin n) := mm K N N (w i)
  have hb (i) : 1/2 ≤ β i := (le_add_of_nonneg_right (by positivity)).trans (good i).1
  have hp (i) : 0 ≤ β i := by linarith [hb i]
  have np : 0 < N := by omega
  have pw (i) : 0 < w i := by unfold w; positivity
  have u := width_grid s np np pw (fun i j e =>
    width_increment g p hM both (hp i) (hp j) (gap i j e))
  have cost (i) : 1 ≤ s.f (T i)/(br (T i):ℝ) * (exp 2 * F) := by
    have b : 0 < (br (T i):ℝ) := (s.mm_pos np np (pw i)).trans_le (s.le_br (T i))
    rw [div_mul_eq_mul_div,one_le_div b]
    have a := (rank i).trans
      (mul_le_mul_of_nonneg_right (width_price g s p (hb i) (near i)) pf)
    exact a.trans_eq (by dsimp [T,w]; ring)
  calc
    _ = ∑ _ : Fin n,(1:ℝ) := by simp
    _ ≤ ∑ i,s.f (T i)/(br (T i):ℝ) * (exp 2 * F) := sum_le_sum fun i _ => cost i
    _ ≤ _ := by
      rw [← sum_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right u (by positivity)

end BorderRank.Tripod.Sharing
