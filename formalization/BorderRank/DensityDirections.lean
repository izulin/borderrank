import BorderRank.DensityPower

/-! # Simultaneous null sets for all characteristics and all scales -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace BorderRank.Exceptional
open MeasureTheory Real Filter Set Tripod
open scoped Classical
universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

def size (K : Type u) [Field K] (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  br (mm K ⌈exp t⌉₊ ⌈exp (p.1*t)⌉₊ ⌈exp (p.2*t)⌉₊)

def cost (K : Type u) [Field K] (p : ℝ × ℝ) (j : ℕ) : ℝ :=
  size K p (j*log 2)/exp (j*log 2*curve 1 p.1 p.2)

theorem same_cost [Infinite K] [Infinite L] (e : ringChar K = ringChar L) (p : ℝ × ℝ) (j : ℕ) :
    cost K p j = cost L p j := by
  unfold cost size
  rw [Characteristic.price_eq e]

theorem increasing (K : Type u) [Field K] {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ p.2) :
    Monotone (size K p) := by
  intro s t h
  exact Nat.cast_le.mpr (mm_crop K (Nat.ceil_mono (exp_le_exp.mpr h))
    (Nat.ceil_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hp)))
    (Nat.ceil_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)))).mono

def Gives (p : ℝ × ℝ) (q : ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
    ∃ A : ℕ, ∀ᶠ j : ℕ in atTop, threshold (Nat.log 2 j) A q < cost K p j

variable {E I : Type} [MeasureSpace E] [MetricSpace E] [Nonempty E] {g : Grid E I}
    {U : Set E} {q : E → ℝ} {p : E → ℝ × ℝ} {B : ℝ}

def Local (g : Grid E I) (U : Set E) (q : E → ℝ) (p : E → ℝ × ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K], Geometry K → Count g U q (fun x => cost K (p x))

theorem patch (hb : 0 ≤ B) (hU : U ⊆ g.region B)
    (hq : ∀ z ∈ U, 1 ≤ q z) (h : Local.{u} g U q p) :
    ∀ᵐ x ∂volume, x ∈ U → Gives.{u} (p x) (q x) := by
  have h₁ (c : ℕ) : ∀ᵐ x ∂volume, x ∈ U →
      ∀ {K : Type u} [Field K] [Infinite K], Geometry K → ringChar K = c →
        ∃ A : ℕ, ∀ᶠ j : ℕ in atTop, threshold (Nat.log 2 j) A (q x) < cost K (p x) j := by
    by_cases e : ∃ (F : Type u) (_ : Field F) (_ : Infinite F), Nonempty (Geometry F) ∧ ringChar F = c
    · obtain ⟨F,_,_,⟨G⟩,ec⟩ := e
      obtain ⟨A,ha⟩ := present hb hU hq (h G)
      filter_upwards [ha] with x hx
      intro hu K _ _ _ ek
      refine ⟨A,?_⟩
      filter_upwards [hx hu] with j hj
      rw [same_cost (ek.trans ec.symm)]
      exact hj
    · exact ae_of_all _ (fun _ _ K fld inf G ec => (e ⟨K,fld,inf,⟨G⟩,ec⟩).elim)
  filter_upwards [ae_all_iff.mpr h₁] with x hx
  intro hu K _ _ G
  exact hx (ringChar K) hu G rfl

theorem rescale {P : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x : ℝ × ℝ × ℝ ∂volume, 0 < x.1 → P (x.2.1/x.1,x.2.2/x.1) := by
  let s := {x | ¬ P x}
  let m := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let t := toMeasurable m s
  have h₀ : m t = 0 := (MeasureTheory.measure_toMeasurable s (μ:=m)).trans (ae_iff.mp h)
  have h₁ : ∀ᵐ x ∂m, x ∉ t := by simpa [ae_iff] using h₀
  have h₂ : Measurable (fun x : ℝ × ℝ × ℝ => x.1⁻¹ • x.2) :=
    measurable_fst.inv.smul measurable_snd
  have h₃ : ∀ᵐ x ∂(volume : Measure ℝ).prod m, x.1⁻¹ • x.2 ∉ t ∨ x.1 ≤ 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (((measurableSet_toMeasurable m s).preimage h₂).compl.union
        (measurableSet_Iic.preimage measurable_fst))).mpr
    apply ae_of_all
    intro a
    by_cases ha : a ≤ 0
    · exact ae_of_all _ (fun _ => .inr ha)
    · have ha' := inv_ne_zero (not_le.mp ha).ne'
      filter_upwards [(Measure.quasiMeasurePreserving_smul m ha').ae h₁] with x hx
      exact .inl hx
  filter_upwards [h₃] with x hx
  intro hpos
  by_contra hn
  apply hx.resolve_right (not_le.mpr hpos)
  apply subset_toMeasurable m s
  have he : x.1⁻¹ • x.2 = (x.2.1/x.1,x.2.2/x.1) := by ext <;> simp [div_eq_mul_inv,mul_comm]
  rwa [he]

theorem Gives.lower {a b c q : ℝ}
    (h : Gives.{u} (b/a,c/a) q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 1 ≤ q)
    [Infinite K] (G : Geometry K) :
    ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(curve a b c) * (log N)^(1/(2*q)) / (log (log N))^A ≤
        br (mm K ⌈(N:ℝ)^a⌉₊ ⌈(N:ℝ)^b⌉₊ ⌈(N:ℝ)^c⌉₊) := by
  obtain ⟨A,hA⟩ := h G
  have h₁ : 0 ≤ curve 1 (b/a) (c/a) := by unfold curve;positivity
  have h₂ := crop_power ha hq h₁ (increasing K (p:=(b/a,c/a)) (by positivity) (by positivity)) hA
  refine ⟨A+1,?_⟩
  have lg : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lg.eventually h₂,eventually_ge_atTop 1] with N hN hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hc' : curve a b c = a * curve 1 (b/a) (c/a) := by
    unfold curve
    field_simp
  change exp (a*log N*curve 1 (b/a) (c/a)) * (log N)^(1/(2*q)) /
    (log (log N))^(A+1) ≤ size K (b/a,c/a) (a*log N) at hN
  simp only [size,div_mul_eq_mul_div] at hN
  rw [rpow_def_of_pos hp,rpow_def_of_pos hp,rpow_def_of_pos hp,rpow_def_of_pos hp,
      hc',show log N * (a*curve 1 (b/a) (c/a)) = a*log N *curve 1 (b/a) (c/a) by ring,
      mul_comm (log N) a]
  convert hN using 1
  congr 5 <;> field_simp

end BorderRank.Exceptional
