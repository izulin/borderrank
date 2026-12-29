import BorderRank.TripodInitial

/-! The initial dyadic length leaves room both for a continuation and
for a final conversion at any admissible stopping point. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Finset Real Steering GoodPath Density
open Walk (Size Leg)
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {B₀ C d B Λ α P u : ℝ} {J M k a n i : ℕ} {H : ℕ → ℝ} {S : Finset ℕ}
  {m : ℕ → ℕ} {x : Position}

structure Funded (C Λ P u : ℝ) (a M k : ℕ) : Prop where
  need : required C Λ P a ≤ (each M k:ℝ)*exp u
  length : Λ ≤ 14*log M + u + duration k

theorem Funded.next (f : Funded C Λ P u a M (n+k)) :
    Funded C Λ P (u+duration n) a M k := by
  constructor
  · apply f.need.trans_eq
    rw [each_cast,each_cast,duration_eq,exp_add,exp_add]
    ring
  · have h := f.length
    rw [duration_eq] at h
    linarith

theorem Funded.enough (f : Funded C Λ P u a M k) (hc : 1 ≤ C) (hm : 1 ≤ M)
    (ht : u+2*n ≤ Λ-rate*cutoff C M+C*log M) : n ≤ k := by
  apply time_order.mp
  have hp : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
  have h₁ := cutoff_price hc hm
  unfold duration at *
  have h₂ := f.length
  unfold duration at h₂
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_left half_upper
    (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

theorem Kept.mesh_le (s : Kept B₀ C d J M H S) (hi : i ∈ S) : (M:ℝ)^14 ≤ exp (rate*i) := by
  have hc := s.many
  have hm : 1 ≤ M := by omega
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₁ := cutoff_price s.bound hm
  have h₂ := mul_le_mul_of_nonneg_left
    (show (cutoff C M:ℝ) ≤ i by exact_mod_cast s.cut i hi) rate_pos.le
  have h₃ := mul_nonneg (show 0 ≤ C by linarith [s.bound]) (log_nonneg
    (show 1 ≤ (M:ℝ) by exact_mod_cast hm))
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  norm_num
  linarith

theorem Kept.funded_stop (s : Kept B₀ C d J M H S)
    (ha : 1 ≤ a) (hi : i ∈ S)
    (f : Funded C Λ (normalizer M d H S) u a M k)
    (hs : (m i:ℝ) ≤ 2*a*exp (rate*i)*H i)
    (ht : duration n ≤ Λ-rate*i-depth x)
    (hz : H i * √(mass S H/(M*logarithm (d^2) M)) ≤ C*exp (depth x-u)) :
    n ≤ k ∧ m i ≤ each M (k-n) := by
  let P := normalizer M d H S
  have hp : 0 ≤ P := by unfold P normalizer; positivity
  have hc : 0 ≤ C := by linarith [s.bound]
  have h₁ : H i ≤ C*exp (depth x-u)*P := by
    have h := mul_le_mul_of_nonneg_right hz hp
    rw [mul_assoc (H i),show √(mass S H/(M*logarithm (d^2) M))*P = 1 from s.normalizer_cancel,
      mul_one] at h
    exact h
  have h₂ : 2*a*exp (rate*i)*H i * exp (duration n) ≤ each M k := by
    apply (mul_le_mul_iff_left₀ (exp_pos u)).mp
    calc
      _ ≤ 2*a*exp (rate*i)*(C*exp (depth x-u)*P)*exp (duration n)*exp u := by gcongr
      _ = 2*C*a*exp (rate*i+depth x+duration n)*P := by
        rw [exp_sub,exp_add,exp_add]
        field_simp
      _ ≤ required C Λ P a := by
        unfold required
        gcongr
        linarith
      _ ≤ _ := f.need
  have hn : n ≤ k := by
    have h₃ : (1:ℝ) ≤ a := by exact_mod_cast ha
    have h₄ : exp (rate*i) ≤ 2*a*exp (rate*i)*H i :=
      (le_mul_of_one_le_left (exp_pos _).le (show 1 ≤ 2*(a:ℝ) by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (s.costs i hi))
    have h₅ := (mul_le_mul_of_nonneg_right ((s.mesh_le hi).trans h₄)
      (exp_pos (duration n)).le).trans h₂
    rw [each_cast] at h₅
    have h₆ : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := s.many;omega)
    exact time_order.mp (exp_le_exp.mp ((mul_le_mul_iff_right₀ (by positivity : 0 < (M:ℝ)^14)).mp h₅))
  refine ⟨hn,?_⟩
  have he : (each M k:ℝ) = each M (k-n)*exp (duration n) := by
    have h₃ := duration_eq (k-n) n
    rw [Nat.sub_add_cancel hn] at h₃
    rw [each_cast,each_cast,h₃,exp_add,mul_assoc]
  rw [he] at h₂
  exact_mod_cast hs.trans ((mul_le_mul_iff_left₀ (exp_pos _)).mp h₂)

theorem stop_play (s : Kept B₀ C d J M H S) (hc' : charge B₀ C ≤ B)
    (ha : 1 ≤ a) (hi : i ∈ S)
    (f : Funded C Λ (normalizer M d H S) u a M k)
    (hs : (m i:ℝ) ≤ 2*a*exp (rate*i)*H i)
    (h₁ : B₀*d^2 ≤ Λ-rate*i-depth x) (h₂ : Λ-rate*i-depth x ≤ 2*B₀*d^2)
    (hx : ‖offset α x‖ ≤ C*d)
    (hz : H i * √(mass S H/(M*logarithm (d^2) M)) ≤ C*exp (depth x-u)) :
    Play J M m (goal (Λ-5) (B*d) α) (profile M k) x (exp (Λ-3)/2) := by
  obtain ⟨n,hn,hn',ht,ht',hl⟩ := s.finish_length h₁ h₂
  obtain ⟨hk,hm⟩ := s.funded_stop ha hi f hs ht hz
  have step := terminal_play s hc' hn hn' hl hi hx ht ht' hm
  rw [Nat.add_sub_of_le hk] at step
  exact step

end BorderRank.Tripod.Capped
