import BorderRank.TripodRectMoment

/-! Fixed-shape consequences, retaining the same exceptional sets for all positive batch sizes. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w : ℝ} {J M j r : ℕ}

theorem box_exists (p : Exceptional.Interior a b c) : ∃ R, Boxed R a b c := by
  let R := max 1 (max a (max b (max c (max (1/a) (max (1/b) (1/c))))))
  have h : 1 ≤ R ∧ a ≤ R ∧ b ≤ R ∧ c ≤ R ∧ 1/a ≤ R ∧ 1/b ≤ R ∧ 1/c ≤ R := by
    simp [R,le_max_iff]
  obtain ⟨hR,ha,hb,hc,ha',hb',hc'⟩ := h
  exact ⟨R,p,hR,(div_le_iff₀ p.1).mp ha',(div_le_iff₀ p.2.1).mp hb',
    (div_le_iff₀ p.2.2.1).mp hc',ha,hb,hc⟩

theorem TwoSided.control (p : TwoSided K a b c C D) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∃ E, Controls E (H K a b c) ∧ Moment E B := by
  obtain ⟨E,F,peak,_,sums⟩ := p.peaks
  let s := surplus a b c
  let A := max 1 s
  have hs : 0 < s := p.positive
  have ha : 1 ≤ A := le_max_left _ _
  have pa := zero_lt_one.trans_le ha
  have sa : s ≤ A := le_max_right _ _
  refine ⟨A*C*(1/s)*A,by positivity,fun j => A*E j,?_,?_⟩
  · intro j r hj hr
    have hp := zero_lt_one.trans_le (p.lower j r hr)
    have ht : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
    refine ⟨hp,le_trans ?_ (mul_le_mul_of_nonneg_left
      (show reciprocal s 1 (H K a b c) j r ≤ E j from (peak j hj).2 ⟨r,hr,rfl⟩) pa.le)⟩
    simp only [reciprocal,Density.excess,Nat.cast_one,div_one,max_eq_right ht,mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [ha,mul_le_mul_of_nonneg_right sa ht]
  · intro M _
    rw [← mul_sum]
    obtain ⟨_,ef,fc⟩ := sums M
    apply (mul_le_mul_of_nonneg_left (ef.trans fc) pa.le).trans
    have hlog : log (1+s*M) ≤ A*log (2+M) :=
      (log_le_log (by positivity) (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right sa (Nat.cast_nonneg M)))).trans
      ((log_stretch ha (Nat.cast_nonneg M)).trans
        (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) pa.le))
    rw [ray,one_pow,div_one]
    change A*(C*(1/s*log (1+s*M))) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ A*C*(1/s) by positivity)]

theorem TwoSided.root (p : TwoSided K a b c C D) (hd : 0 < D) (hj : 1 ≤ j) :
    H K a b c j 1 ≤ D*√(1+surplus a b c)*√(j:ℝ) := by
  apply (p.upper j hj).trans
  have hs := p.positive
  rw [mul_assoc,← sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [show (1:ℝ) ≤ j by exact_mod_cast hj])) hd.le

/-- The rank of one dyadic matrix product is its ideal price times a factor
of order √j on a set of positive lower logarithmic density, and a factor
j^(1/2+o(1)) on a single set of natural density one. -/
def Typical (K : Type u) [Field K] (a b c : ℝ) : Prop :=
  ∃ (L : ℝ) (P Q : ℕ → Prop), 0 < L ∧
    (∀ M : ℕ, 1 ≤ M → (1/2)*log ((M:ℝ)+1) ≤ ∑ j ∈ (Icc 1 M).filter P, 1/(j:ℝ)) ∧
    (∀ j : ℕ, 1 ≤ j → P j → √(j:ℝ) ≤ L*H K a b c j 1 ∧ H K a b c j 1 ≤ L*√(j:ℝ)) ∧
    Tendsto (fun M : ℕ => (((Icc 1 M).filter (fun j => ¬ Q j)).card:ℝ)/M) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, Q j →
      (j:ℝ)^((1:ℝ)/2-ε) ≤ H K a b c j 1 ∧ H K a b c j 1 ≤ (j:ℝ)^((1:ℝ)/2+ε))

theorem TwoSided.typical (p : TwoSided K a b c C D) (hc : 0 < C) (hd : 0 < D) :
    Typical K a b c := by
  obtain ⟨B,hb,E,he,hm⟩ := p.control hc
  let L := max (2*√B) (D*√(1+surplus a b c))
  have h₁ : 2*√B ≤ L := le_max_left _ _
  have h₂ : D*√(1+surplus a b c) ≤ L := le_max_right _ _
  have hl : 0 < L := lt_of_lt_of_le (by positivity) h₁
  have one (j : ℕ) (hj : 1 ≤ j) : H K a b c j 1 ≤ L*√(j:ℝ) :=
    (p.root hd hj).trans (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _))
  refine ⟨L,fun j => Good (H K a b c) j L,fun j => Good (H K a b c) j (Density.loss j),
    hl,?_,?_,natural_density he hb hm,?_⟩
  · intro M hM
    apply le_trans _ (log_density he hb hm hl hM)
    have ht := pow_le_pow_left₀ (show 0 ≤ 2*√B by positivity) h₁ 2
    rw [mul_pow,sq_sqrt hb.le] at ht
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (le_add_of_nonneg_left (by positivity)))
    have hx : 2*B/L^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [ht])
    linarith only [hx]
  · intro j hj hg
    exact ⟨by simpa using hg 1 le_rfl,one j hj⟩
  · intro ε hε
    have ub := (eventually_ge_atTop 1).mono one
    filter_upwards [exponent_sandwich (H:=H K a b c) L ub hε] with j hj h
    exact (hj h).2

theorem fixed [Infinite K] (game : Policies) (G : Geometry K)
    (p : Exceptional.Interior a b c) : Typical K a b c := by
  obtain ⟨R,z⟩ := box_exists p
  obtain ⟨_,_,hc,hd,u⟩ := moments.{u} game R z.bound
  exact (u G z).typical hc hd

end BorderRank.Tripod.Capped.Rect
