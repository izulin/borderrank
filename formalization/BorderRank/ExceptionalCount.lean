import BorderRank.ExceptionalSharing
import BorderRank.DensityFixed

/-! # From finite stopping payoffs to the two counting estimates in Appendix H -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Real Steering Filter
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms}
    {s : Contact K h} {o : Leg} {k : ℕ} {v L r d ell : ℝ}

def target (Q : Triple) (t : ℝ) : Triple := fun i => if i=0 then Q i - t else Q i

/-- Capacity for a single width. The initial wire is chosen after the
widths have been fixed. The cost only counts scalar slots. -/
def Can (s : Contact K h) (o : Leg) (ell v L : ℝ) (y : Triple) : Prop :=
  (∀ k, 0 ≤ cap ell y k) ∧
  ∃ a : Size, (a 0:ℝ)+a 1+a 2 ≤ L*exp (rate h y) ∧ Yield s (cap ell y) y a ⟨o,0⟩ v

theorem interval (pv : 0 < v) (pl : 0 < L) (_pr : 0 < r) (pe : 0 ≤ ell) (pd : 0 < d)
    (hY : 16*ratio ell v ≤ exp (h.Y*(1-(h.Y+h.Z))*d))
    (hZ : 16*ratio ell v ≤ exp (h.Z*(1-(h.Y+h.Z))*d))
    {Q : Triple} (ok : ∀ t ∈ Set.Icc r (2*r), Can s o ell v L (target Q t)) :
    r*v ≤ 8*d*L := by
  let N := ⌈r/d⌉₊
  let t (i : Fin N) := 2*r-i.val*d
  have h₁ (i : Fin N) : t i ∈ Set.Icc r (2*r) := by
    have h₂ := (Nat.lt_ceil.mp i.isLt)
    rw [lt_div_iff₀ pd] at h₂
    exact ⟨by unfold t;linarith,sub_le_self _ (by positivity)⟩
  have a := collect (y:=fun i => target Q (t i)) pv pl pe pd.le hY hZ
    (fun i => (ok _ (h₁ i)).1)
    (by intro i j e; simp only [target,ite_true,t,e,Nat.cast_add,Nat.cast_one];ring)
    (by intro i j; simp [target]) (by intro i j; simp [target]) (fun i => (ok _ (h₁ i)).2)
  have u : r ≤ (N:ℝ)*d := (div_le_iff₀ pd).mp (Nat.le_ceil _)
  linarith only [mul_le_mul_of_nonneg_right u pv.le,mul_le_mul_of_nonneg_left a pd.le]

theorem step_size {g e : ℝ} (hv : 1 ≤ v) (hp : 1 ≤ e) (hg : 40/e ≤ g) :
    16*ratio (e^2) v ≤ exp (g*e^4) := by
  have p : 0 < e := by linarith
  have h : 32 ≤ exp 32 := by linarith [add_one_le_exp 32]
  calc
    _ ≤ 16 * (2 * exp (2*(e^2+1))) :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv) (by norm_num)
    _ ≤ exp 32 * exp (2*(e^2+1)) := by
      linarith only [mul_le_mul_of_nonneg_right h (exp_pos (2*(e^2+1))).le]
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      have h₁ : 40 ≤ g*e := (div_le_iff₀ p).mp hg
      linarith only [mul_le_mul_of_nonneg_right h₁ (pow_pos p 3).le,
        one_le_pow₀ (n:=2) hp,pow_le_pow_right₀ hp (by decide : (2:ℕ) ≤ 3)]

def level (n q a : ℝ) := (n/a)^(1/q)

def Return (K : Type u) [Field K] (k P : ℕ) (n q a L : ℝ) : Prop :=
  ∃ (h : Arms) (s : Contact K h) (o : Leg) (Q : Triple) (B : ℝ),
    1 ≤ B ∧ 40/poly k ≤ h.Y*(1-(h.Y+h.Z)) ∧ 40/poly k ≤ h.Z*(1-(h.Y+h.Z)) ∧
    ∀ t ∈ Set.Icc (radius k) (2*radius k),
        Can s o (poly k^2) (B * level n q a) (L*B*radius k*poly k^P) (target Q t)

theorem finite {P A : ℕ} {n q a : ℝ} (hp : 8 ≤ poly k)
    (ha : 0 < a) (hq : 1 ≤ q) (hA : q ≤ A) (hl : 1 ≤ L)
    (ok : a ≤ n → Return K k P n q a L) :
    n ≤ poly k ^ ((P+5)*A) * L^q * a := by
  have pp := poly_pos k
  have pr := radius_pos k
  have pl := zero_lt_one.trans_le hl
  have pq := zero_lt_one.trans_le hq
  have pe := poly_ge k
  rcases le_total n a with hn|hn
  · exact hn.trans (le_mul_of_one_le_left ha.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ pe) (one_le_rpow hl pq.le)))
  obtain ⟨h,s,o,Q,B,hb,hy,hz,hc⟩ := ok hn
  have pb := zero_lt_one.trans_le hb
  have pn := ha.trans_le hn
  have h₀ : 1 ≤ level n q a := one_le_rpow ((one_le_div ha).mpr hn) (by positivity)
  have h₁ := one_le_mul_of_one_le_of_one_le hb h₀
  have h₂ := interval (zero_lt_one.trans_le h₁) (by positivity) pr (sq_nonneg _)
    (pow_pos pp 4) (step_size h₁ pe hy) (step_size h₁ pe hz) hc
  have h₃ : level n q a ≤ poly k^(P+5)*L := by
    rw [pow_add]
    apply le_of_mul_le_mul_left _ (mul_pos pr pb)
    linarith only [h₂,mul_le_mul_of_nonneg_right hp
      (show 0 ≤ radius k * B*L*poly k^P*poly k^4 by positivity)]
  have h₄ := Real.rpow_le_rpow (zero_le_one.trans h₀) h₃ pq.le
  rw [level,← Real.rpow_mul (by positivity),one_div_mul_cancel pq.ne',Real.rpow_one,
    Real.mul_rpow (by positivity) pl.le] at h₄
  apply (div_le_iff₀ ha).mp
  apply h₄.trans
  rw [pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_natCast _ A]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ pe) hA

variable {E I : Type} [MeasureTheory.MeasureSpace E] [MetricSpace E]

def FiniteReturn (g : Grid E I) (U : Set E) (q : E → ℝ) (p : E → ℝ × ℝ) : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
    ∃ P : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ a < blocks k, ∀ z ∈ U, ∀ L : ℝ, 0 ≤ L →
      ∀ (S : Finset I) (x : I → E) (j : I → ℕ), S.Nonempty →
        (∀ i ∈ S, x i ∈ U ∧ dist (x i) z ≤ width k ∧
          g.code (1/M k) (x i) = i ∧ block k a (j i) ∧ cost K (p (x i)) (j i) ≤ L) →
        1 ≤ L ∧ (radius k ^ (g.dim-1) ≤ S.card →
          Return K k P S.card (q z) (radius k ^ (g.dim-1)) L)

theorem local_count {g : Grid E I} {U : Set E} {q : E → ℝ} {p : E → ℝ × ℝ} {A : ℕ}
    (hq : ∀ z ∈ U, 1 ≤ q z ∧ q z ≤ A)
    (hr : FiniteReturn.{u} g U q p) : Local.{u} g U q p := by
  intro K _ _ G
  obtain ⟨P,hP⟩ := hr G
  refine ⟨(P+5)*A,?_⟩
  filter_upwards [hP,eventually_ge_atTop 8] with k hk he
  intro a ha z hz L hL S x j h
  have pr := radius_pos k
  have pp := poly_pos k
  by_cases hs : S.Nonempty
  · obtain ⟨hl,ok⟩ := hk a ha z hz L hL S x j hs h
    exact finite (by unfold poly;exact_mod_cast (by omega : 8 ≤ k+1))
      (by positivity) (hq z hz).1 (hq z hz).2 hl ok
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    positivity

end BorderRank.Exceptional.Stop
