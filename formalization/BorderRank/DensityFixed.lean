import BorderRank.DensityDirections
import BorderRank.StrictUpper

/-! # The almost-everywhere conclusions of Theorem 4.3
The local input is the finite marked-cell estimate of Appendix H.
No measure or limiting assumption on ranks is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional
open MeasureTheory Real Filter Set Tripod
open scoped Classical
universe u

def Interior (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ b*c < a*(b+c) ∧ a*c < b*(a+c) ∧ a*b < c*(a+b)

def margin (p : ℝ × ℝ) :=
  min (min p.1 p.2)
    (min (p.1+p.2-p.1*p.2) (min (p.1*(1+p.2)-p.2) (p.2*(1+p.1)-p.1)))

def strip (n : ℕ) := Icc (1/2+1/((n:ℝ)+1)) (n:ℝ)
def sheet (n : ℕ) := {p : ℝ × ℝ | 1/((n:ℝ)+1) ≤ margin p ∧ p.1 ≤ n ∧ p.2 ≤ n}

def LineCount : Prop := ∀ n : ℕ, Local.{u} line (strip n)
  (fun β => 2*max 1 β) (fun β => (1,β))
def PlaneCount : Prop := ∀ n : ℕ, Local.{u} plane (sheet n) (fun _ => 1) id

theorem at_strip {β : ℝ} (h : 1/2 < β) : ∃ n : ℕ, β ∈ strip n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max β (1/(β-1/2)))
  obtain ⟨hb,hb'⟩ := max_lt_iff.mp hn
  have hp : 0 < β-1/2 := by linarith
  rw [div_lt_iff₀ hp] at hb'
  exact ⟨n,by rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)];linarith,hb.le⟩

theorem at_sheet {p : ℝ × ℝ} (h : 0 < margin p) : ∃ n : ℕ, p ∈ sheet n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/margin p) (max p.1 p.2))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ h] at hl
  exact ⟨n,(div_le_iff₀ (by positivity)).mpr (by linarith),
    (max_lt_iff.mp hu).1.le,(max_lt_iff.mp hu).2.le⟩

theorem sheet_bound (n : ℕ) : sheet n ⊆ plane.region n := by
  intro x hx
  have hp : 0 < margin x := lt_of_lt_of_le (by positivity) hx.1
  obtain ⟨hl,hr⟩ := lt_min_iff.mp (lt_min_iff.mp hp).1
  exact ⟨⟨hl.le,hx.2.1⟩,hr.le,hx.2.2⟩

theorem strip_bound (n : ℕ) : strip n ⊆ line.region n := fun _ hx =>
  ⟨le_trans (by positivity) hx.1,hx.2⟩

theorem margin_pos {a b c : ℝ} (h : Interior a b c) :
    0 < margin (b/a,c/a) := by
  obtain ⟨ha,hb,hc,hu,hv,hw⟩ := h
  unfold margin
  apply lt_min (lt_min (by positivity) (by positivity))
  apply lt_min
  · field_simp
    linarith
  apply lt_min <;> field_simp <;> linarith

theorem plane_ae (h : PlaneCount.{u}) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < margin p → Gives.{u} p 1 := by
  have hn (n : ℕ) := patch (Nat.cast_nonneg _) (sheet_bound n) (fun _ _ => le_rfl) (h n)
  filter_upwards [ae_all_iff.mpr hn] with p hp
  intro h₁
  obtain ⟨n,h₂⟩ := at_sheet h₁
  exact hp n h₂

theorem line_ae (h : LineCount.{u}) :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β → Gives.{u} (1,β) (2*max 1 β) := by
  have hn (n : ℕ) := patch (Nat.cast_nonneg _) (strip_bound n)
    (q:=fun β => 2*max 1 β) (fun β _ => by linarith [le_max_left (1:ℝ) β]) (h n)
  filter_upwards [ae_all_iff.mpr hn] with β hp
  intro h₁
  obtain ⟨n,h₂⟩ := at_strip h₁
  exact hp n h₂

/-- The bound on the line in part (iii), simultaneously in all
characteristics. -/
theorem one_parameter (h : LineCount.{u}) :
    ∀ᵐ β : ℝ ∂volume, 1/2 < β →
      ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve 1 1 β) * (log N)^(1/(4*max 1 β)) / (log (log N))^A ≤
          br (mm K N N ⌈(N:ℝ)^β⌉₊) := by
  filter_upwards [line_ae h] with β hβ
  intro hp K _ _ G
  have h₁ : Gives.{u} (1/1,β/1) (2*max 1 β) := by rw [div_one,div_one];exact hβ hp
  simpa only [rpow_one,Nat.ceil_natCast,show (2:ℝ)*(2*max 1 β) = 4*max 1 β by ring] using
    h₁.lower zero_lt_one zero_lt_one (by linarith) (by linarith [le_max_left (1:ℝ) β]) G

/-- The lower bound on the full three-dimensional set in part (ii). -/
theorem two_parameter_lower (h : PlaneCount.{u}) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
        ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤
            br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊) := by
  filter_upwards [rescale (plane_ae h)] with p hp
  intro a b c hi K _ _ G
  have h₁ : Gives.{u} (b/a,c/a) 1 := hp hi.1 (margin_pos hi)
  simpa only [mul_one,← sqrt_eq_rpow] using
    h₁.lower hi.1 hi.2.1 hi.2.2.1 le_rfl G

def FixedUpper (a b c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K] [Infinite K],
    ∀ᶠ N : ℕ in atTop,
      (br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊):ℝ) ≤
        C * (N:ℝ)^(curve a b c) * √(log N)

variable {a b c : ℝ}

theorem curve_scale (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    curve (a*t) (b*t) (c*t) = curve a b c * t := by
  unfold curve
  field_simp

theorem sorted_upper (h : Interior a b c) (ha : c ≤ a) (hb : c ≤ b) :
    FixedUpper.{u} a b c := by
  obtain ⟨pa,pb,pc,_,_,h₁⟩ := h
  let A := max (a/c) (b/c)
  have h₂ : 1 ≤ A := ((one_le_div pc).mpr ha).trans (le_max_left _ _)
  have h₃ : a ≤ A*c := (div_le_iff₀ pc).mp (le_max_left _ _)
  have h₄ : b ≤ A*c := (div_le_iff₀ pc).mp (le_max_right _ _)
  obtain ⟨C,B,hC,hB,run⟩ := Steering.strict_upper.{u} A h₂
  have pw : 0 < curve a b c := by unfold curve;positivity
  refine ⟨C*√(curve a b c),by positivity,?_⟩
  intro K _ _
  have lg : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lg.eventually (eventually_gt_atTop 0),
    lg.eventually (eventually_ge_atTop (B/curve a b c))] with N hn hp he
  have ht := curve_scale pa pb pc hp
  have hp' : (0:ℝ) < N := by exact_mod_cast hn
  have est := run (F:=K) (a*log N) (b*log N) (c*log N) (by positivity)
    (mul_le_mul_of_nonneg_right ha hp.le) (mul_le_mul_of_nonneg_right hb hp.le)
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h₃ hp.le)
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h₄ hp.le)
    (by linarith only [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (log N))])
    (by rw [ht,mul_comm];exact (div_le_iff₀ pw).mp he)
  rw [ht,sqrt_mul pw.le] at est
  simp only [rpow_def_of_pos hp',mul_comm (log N)]
  exact est.trans_eq (by ring)

theorem FixedUpper.rotate (h : FixedUpper.{u} b c a) : FixedUpper.{u} a b c := by
  obtain ⟨C,hC,run⟩ := h
  refine ⟨C,hC,?_⟩
  intro K _ _
  filter_upwards [run (K:=K)] with N hN
  have e := rotate_eq K 1 ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊
  rw [br_one,br_one] at e
  rw [← e,show curve a b c = curve b c a by unfold curve;ring]
  exact hN

theorem Interior.rotate (h : Interior a b c) : Interior b c a := by
  obtain ⟨pa,pb,pc,ha,hb,hc⟩ := h
  exact ⟨pb,pc,pa,by linarith,by linarith,ha⟩

theorem fixed_upper (h : Interior a b c) : FixedUpper.{u} a b c := by
  rcases le_total c a with h₁|h₁
  · rcases le_total c b with h₂|h₂
    · exact sorted_upper h h₁ h₂
    · exact (sorted_upper h.rotate.rotate h₂ (h₂.trans h₁)).rotate.rotate
  · rcases le_total a b with h₂|h₂
    · exact (sorted_upper h.rotate h₂ h₁).rotate
    · exact (sorted_upper h.rotate.rotate (h₂.trans h₁) h₂).rotate.rotate

theorem two_parameter (h : PlaneCount.{u}) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, let a := p.1; let b := p.2.1; let c := p.2.2
      Interior a b c → ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
        ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          (N:ℝ)^(curve a b c) * √(log N) / (log (log N))^A ≤
            br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊) ∧
          (br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊):ℝ) ≤
            C * (N:ℝ)^(curve a b c) * √(log N) := by
  filter_upwards [two_parameter_lower h] with p hp
  intro a b c hi K _ _ G
  obtain ⟨C,hC,upper⟩ := fixed_upper.{u} hi
  obtain ⟨A,low⟩ := hp hi G
  exact ⟨C,A,hC,low.and (upper (K:=K))⟩

end BorderRank.Exceptional
