import BorderRank.TripodRectTerminal

/-! Paying the nonuniform terminal profile out of a dyadic reserve. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w u : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

namespace Frame

variable (f : Frame g h L w B₀ C d)
include f

theorem enough (q : Funded C Λ P u a M k) (hm : 1 ≤ M)
    (ht : u+2*n ≤ Λ-w*cutoff (reserve L C) M+C*log M) : n ≤ k := by
  apply time_order.mp
  have hp : 0 ≤ log M := log_nonneg (by exact_mod_cast hm)
  have h₁ := f.cutoff_paid hm
  unfold duration at *
  have h₂ := q.length
  unfold duration at h₂
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_left half_upper
    (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

theorem mesh_le (s : Saved L B₀ C d J M H S) (hi : i ∈ S) : (M:ℝ)^14 ≤ exp (w*i) := by
  have hc := s.many
  have hm : 1 ≤ M := by omega
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₁ := f.cutoff_paid hm
  have h₂ := mul_le_mul_of_nonneg_left
    (show (cutoff (reserve L C) M:ℝ) ≤ i by exact_mod_cast s.cut i hi) f.fast.le
  have h₃ := mul_nonneg (show 0 ≤ C by linarith [f.bound]) (log_nonneg
    (show 1 ≤ (M:ℝ) by exact_mod_cast hm))
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  norm_num
  linarith

theorem funded_stop {m : ℕ → ℕ} (s : Saved L B₀ C d J M H S)
    (ha : 1 ≤ a) (hi : i ∈ S)
    (q : Funded C Λ (normalizer M d H S) u a M k)
    (hs : (m i:ℝ) ≤ 2*a*exp (w*i)*H i)
    (ht : duration n ≤ Λ-w*i-depth g.z x)
    (hz : H i * √(mass S H/(M*logarithm (d^2) M)) ≤ C*exp (depth g.z x-u)) :
    n ≤ k ∧ m i ≤ each M (k-n) := by
  let P := normalizer M d H S
  have hp : 0 ≤ P := by unfold P normalizer; positivity
  have hc : 0 ≤ C := by linarith [f.bound]
  have h₁ : H i ≤ C*exp (depth g.z x-u)*P := by
    have h := mul_le_mul_of_nonneg_right hz hp
    rw [mul_assoc (H i),show √(mass S H/(M*logarithm (d^2) M))*P = 1 from s.normalizer_cancel,
      mul_one] at h
    exact h
  have h₂ : 2*a*exp (w*i)*H i * exp (duration n) ≤ each M k := by
    apply (mul_le_mul_iff_left₀ (exp_pos u)).mp
    calc
      _ ≤ 2*a*exp (w*i)*(C*exp (depth g.z x-u)*P)*exp (duration n)*exp u := by gcongr
      _ = 2*C*a*exp (w*i+depth g.z x+duration n)*P := by
        rw [exp_sub,exp_add,exp_add]
        field_simp
      _ ≤ required C Λ P a := by
        unfold required
        gcongr
        linarith
      _ ≤ _ := q.need
  have hn : n ≤ k := by
    have h₃ : (1:ℝ) ≤ a := by exact_mod_cast ha
    have h₄ : exp (w*i) ≤ 2*a*exp (w*i)*H i :=
      (le_mul_of_one_le_left (exp_pos _).le (show 1 ≤ 2*(a:ℝ) by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (s.costs i hi))
    have h₅ := (mul_le_mul_of_nonneg_right ((f.mesh_le s hi).trans h₄)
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

theorem pay_stop (s : Contact K h) (li : ∀ j, s.Li j)
    (kpt : Saved L B₀ C d J M (fee K g w) S) (v : Stop.Histogram g (meshSlots M))
    (hi : i ∈ S) (q : Funded C Λ (normalizer M d (fee K g w) S) u ⌈L⌉₊ M k)
    (h₁ : B₀*d^2 ≤ Λ-w*i-depth g.z x) (h₂ : Λ-w*i-depth g.z x ≤ 2*B₀*d^2)
    (hx : ‖offset g.z α x‖ ≤ C*d)
    (hz : fee K g w i * √(mass S (fee K g w)/(M*logarithm (d^2) M)) ≤ C*exp (depth g.z x-u)) :
    Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens k) x (exp (Λ-3)/2) := by
  obtain ⟨n,hn,hn',ht,ht',hl⟩ := (f.active kpt).finish_length h₁ h₂
  let m := fun i => ⌈L⌉₊ * br (Stop.product K (rayAt g w i))
  have hm : (m i:ℝ) ≤ 2*⌈L⌉₊*exp (w*i)*fee K g w i := by
    rw [fee,mul_assoc (2*(⌈L⌉₊:ℝ)),mul_div_cancel₀ _ (exp_pos _).ne']
    unfold m
    push_cast
    linarith only [show 0 ≤ (⌈L⌉₊:ℝ)*br (Stop.product K (rayAt g w i)) by positivity]
  have ha : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr f.pos
  obtain ⟨hk,hk'⟩ := f.funded_stop (m:=m) kpt ha hi q hm ht hz
  have hs (j : Leg) : br (Stop.product K (rayAt g w i)) ≤ v.lens (k-n) j :=
    (Nat.mul_le_mul_left_iff ha).mp (hk'.trans (f.lens v _ _))
  have step := f.terminal s li kpt v hn hn' hl hx ht ht' hs
  rw [Nat.add_sub_of_le hk] at step
  exact step

end Frame
end BorderRank.Tripod.Capped.Rect
