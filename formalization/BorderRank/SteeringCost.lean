import BorderRank.Steering

/-!
Appendix F, the exit scale of the algorithm and its interpolation cost.
Choosing the last dyadic time below w/(4(1+w−x−y)) works directly with
the logarithmic gap and avoids dividing by the distance to the threshold.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open Real

def threshold (x y : ℝ) : ℝ := x*y/(x+y)

def strictPrice (x y z : ℝ) : ℝ := (x*y + x*z + y*z)^2 / (4*x*y*z)

theorem gap_square {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    strictPrice x y z - (x+y) =
      (x+y)^2 / (4*x*y*z) * (z - threshold x y)^2 := by
  unfold strictPrice threshold
  field_simp
  ring

theorem price_square {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    strictPrice x y z =
      (x+y)^2 / (4*x*y*z) * (z + threshold x y)^2 := by
  unfold strictPrice threshold
  field_simp
  ring

theorem gap_nonneg {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x+y ≤ strictPrice x y z := by
  rw [← sub_nonneg, gap_square hx hy hz]
  positivity

theorem price_comparable {x y z M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hyx : y ≤ x) (hM : x ≤ M*y) (hq : threshold x y ≤ z) :
    strictPrice x y z ≤ (M+3)*z := by
  have hq0 : 0 < threshold x y := by unfold threshold; positivity
  rw [price_square hx hy hz]
  calc
    _ ≤ (x+y)^2 / (4*x*y*z) * (2*z)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_self_le_mul_self (by positivity : 0 ≤ z + threshold x y)
        (by linarith : z + threshold x y ≤ 2*z)]
    _ = ((x+y)^2 / (x*y))*z := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hz.le
      apply (div_le_iff₀ (by positivity : 0 < x*y)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hM hx.le,
        mul_le_mul_of_nonneg_right hyx hy.le]

/-- The normalized price increases by at most a constant when the shortest
log side is padded by B times the square root of the exit time. -/
theorem price_of_shift {x y z w s B M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : w = strictPrice x y z)
    (hs : 0 < s) (hsw : s ≤ w) (hB : 0 ≤ B)
    (hM : w ≤ M*z) (hsm : (z - threshold x y) * √s ≤ w) :
    strictPrice x y (z+B*√s) ≤ w + M^2*(2*B+B^2) := by
  have hw0 : 0 < w := hs.trans_le hsw
  have hq0 : 0 < threshold x y := by unfold threshold; positivity
  have htmp : 0 < z+B*√s := by positivity
  let c := (x+y)^2 / (4*x*y*z)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : (x+y)^2 / (4*x*y*(z+B*√s)) ≤ c := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < 4*x*y*z)
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ B*√s by positivity]) (by positivity)
  have hw' : w = c*(z+threshold x y)^2 := hw.trans (price_square hx hy hz)
  have hcw : c*w ≤ M^2 := by
    have hbound : c * z^2 ≤ w := by
      rw [hw']
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith
    apply le_of_mul_le_mul_right _ (by positivity : 0 < z^2)
    calc
      c*w*z^2 = c*z^2*w := by ring
      _ ≤ w*w := mul_le_mul_of_nonneg_right hbound hw0.le
      _ ≤ (M*z)*(M*z) := mul_self_le_mul_self hw0.le hM
      _ = _ := by ring
  have hinc : (z+B*√s-threshold x y)^2 ≤
      (z-threshold x y)^2 + w*(2*B+B^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsm hB,
      mul_le_mul_of_nonneg_left hsw (sq_nonneg B),
      congrArg (B^2 * ·) (sq_sqrt hs.le)]
  have hbase : c * (z - threshold x y)^2 = w - (x+y) := by rw [hw, gap_square hx hy hz]
  apply sub_le_sub_iff_right (x+y) |>.mp
  rw [gap_square hx hy htmp]
  calc
    _ ≤ c * (z+B*√s-threshold x y)^2 :=
      mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ ≤ c * ((z-threshold x y)^2 + w*(2*B+B^2)) := mul_le_mul_of_nonneg_left hinc hc
    _ = w - (x+y) + c*w*(2*B+B^2) := by rw [mul_add, hbase]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcw (by positivity : 0 ≤ 2*B+B^2)]

/-- Keep the latest scale no smaller than the fixed terminal scale.
The output index counts powers of two above that scale. -/
theorem dyadic_floor {u a : ℝ} (hu : 0 < u) :
    ∃ k : ℕ, a < 2*(u*2^k) ∧ (k=0 ∨ u*2^k ≤ a) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a/u) (by norm_num : (1:ℝ) < 2)
  have hex : ∃ m : ℕ, a < 2*(u*2^m) := by
    have hv := (div_lt_iff₀ hu).mp hn
    exact ⟨n, by nlinarith [show 0 < u*2^n by positivity]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  by_cases h : Nat.find hex = 0
  · exact Or.inl h
  · right
    have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero h
    have hb := le_of_not_gt (Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos))
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    linarith

theorem choose_exit {x y z w u : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hzy : z ≤ y) (hw : w = strictPrice x y z) (hq : threshold x y ≤ z)
    (hu : 0 < u) (huw : u ≤ w/4) :
    ∃ k : ℕ, let s := u * 2^k
      s ≤ w/4 ∧ w/s ≤ 8*(1 + (w-(x+y))) ∧
      (k=0 ∨ (z-threshold x y)*√s ≤ w) := by
  have hxy : x+y ≤ w := hw.symm ▸ gap_nonneg hx hy hz
  have hw0 : 0 < w := by linarith
  let g := w-(x+y)
  have hg : 0 ≤ g := sub_nonneg.mpr hxy
  have hg1 : 0 < 4*(1+g) := by positivity
  obtain ⟨k, hk, hk'⟩ := dyadic_floor (a:=w/(4*(1+g))) hu
  let s : ℝ := u*2^k
  have hs : 0 < s := by unfold s; positivity
  have hwg : w/s ≤ 8*(1+g) := by
    apply (div_le_iff₀ hs).mpr
    change w / (4*(1+g)) < 2*s at hk
    linarith [(div_lt_iff₀ hg1).mp hk]
  refine ⟨k, ?_⟩
  change s ≤ w/4 ∧ w/s ≤ 8*(1+g) ∧ (k=0 ∨ (z-threshold x y)*√s ≤ w)
  rcases hk' with he | he
  · have hs' : s = u := by simp [s, he]
    exact ⟨hs'.symm ▸ huw, hwg, Or.inl he⟩
  change s ≤ w/(4*(1+g)) at he
  have hbound := (le_div_iff₀ hg1).mp he
  have hsw : s ≤ w/4 := by nlinarith
  refine ⟨hsw, hwg, Or.inr ?_⟩
  have hgap : (z-threshold x y)^2 * w = (z+threshold x y)^2 * g := by
    unfold g
    rw [hw, gap_square hx hy hz, price_square hx hy hz]
    ring
  have hz2 : (z+threshold x y)^2 ≤ (2*w)^2 := by
    have hq0 : 0 < threshold x y := by unfold threshold; positivity
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ z+threshold x y)
      (by linarith : z+threshold x y ≤ 2*w)]
  apply le_of_sq_le_sq _ hw0.le
  rw [mul_pow, sq_sqrt hs.le]
  apply le_of_mul_le_mul_right _ hw0
  calc
    _ = (z+threshold x y)^2 * g * s := by rw [← hgap]; ring
    _ ≤ (2*w)^2 * g * s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz2 hg) hs.le
    _ = w^2 * (4*g*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem price_mono {x y z v : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hq : threshold x y ≤ z) (hv : z ≤ v) : strictPrice x y z ≤ strictPrice x y v := by
  have hv0 := hz.trans_le hv
  have hq0 : 0 < threshold x y := by unfold threshold; positivity
  rw [price_square hx hy hz, price_square hx hy hv0]
  have hq2 : threshold x y ^ 2 ≤ z*v := by
    rw [sq]
    exact mul_le_mul hq (hq.trans hv) hq0.le hz.le
  have hdiff : z*(v+threshold x y)^2 - v*(z+threshold x y)^2 =
      (v-z)*(z*v-threshold x y^2) := by ring
  have hdiff' : v*(z+threshold x y)^2 ≤ z*(v+threshold x y)^2 := by
    linarith only [hdiff, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hq2)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hdiff' (by positivity : 0 ≤ 4*x*y*(x+y)^2)]

/-- Number of halvings needed for the logarithmic price correction at time s. -/
def halvings (w s : ℝ) : ℕ := ⌈(w + log (w/s)/2) / log 2⌉₊

theorem ceiling_budget {w s : ℝ} (hs : 0 < s) (hsw : s ≤ w) :
    let n := halvings w s
    w + log (w/s)/2 ≤ n*log 2 ∧
    n*log 2 < w + log (w/s)/2 + log 2 ∧
    (2 : ℝ)^n ≤ 2*exp w*√(w/s) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hw := hs.trans_le hsw
  have hw' := log_nonneg ((one_le_div hs).mpr hsw)
  have hp : 0 ≤ (w+log (w/s)/2) / log 2 := by positivity
  let n := halvings w s
  have hlow : w+log (w/s)/2 ≤ n*log 2 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hhigh : (n:ℝ)*log 2 < w+log (w/s)/2 + log 2 := by
    have ha : (n:ℝ) < (w+log (w/s)/2) / log 2 + 1 := Nat.ceil_lt_add_one hp
    have hb := mul_lt_mul_of_pos_right ha hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hb
    linarith
  refine ⟨hlow, hhigh, ?_⟩
  have hc := exp_monotone hhigh.le
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2), exp_add, exp_add, exp_half,
    exp_log (by positivity : 0 < w/s), exp_log (by norm_num : (0:ℝ) < 2)] at hc
  change (2:ℝ)^n ≤ _
  linarith

theorem sqrt_factor {w s v H g : ℝ} (hw : 1 ≤ w) (hs : 0 < s) (hH : 0 ≤ H)
    (hg : 0 ≤ g) (hv : v ≤ w + H) (hexit : w/s ≤ 8*(1+g)) :
    √(v/s) ≤ √(8*(1+H)) * (1+√g) := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 8*(1+H))]
  calc
    _ ≤ ((1+H)*w)/s :=
      div_le_div_of_nonneg_right (by nlinarith) hs.le
    _ = (1+H)*(w/s) := by ring
    _ ≤ (1+H)*(8*(1+g)) := mul_le_mul_of_nonneg_left hexit (by positivity)
    _ = 8*(1+H)*(1+g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_sqrt hg, sqrt_nonneg g]) (by positivity)

def shiftAllowance (M B : ℝ) : ℝ := (M+3)^2*(2*B+B^2)

def costConstant (M B : ℝ) : ℝ :=
  2*exp (shiftAllowance M B)*√(8*(1+shiftAllowance M B))

def pad (k : ℕ) (B s : ℝ) : ℝ := if k = 0 then 0 else B*√s

/-- A dyadic exit and a rounded starting time with a uniform upper bound on
the initial interpolation cost. The constant is independent of the gap and
of the (fixed) smallest allowed exit time u. -/
theorem construction_budget {x y z w M u B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hzy : z ≤ y) (hyx : y ≤ x) (hM : x ≤ M*y)
    (hw : w = strictPrice x y z) (hq : threshold x y ≤ z)
    (hu : 1 ≤ u) (huw : u ≤ w/4) (hB : 0 ≤ B) :
    ∃ k : ℕ, let s := u*2^k
      let v := strictPrice x y (z + pad k B s)
      let n := halvings v s
      s ≤ w/4 ∧ (k = 0 ∨ (z-threshold x y)*√s ≤ w) ∧
      w ≤ v ∧ v ≤ w + shiftAllowance M B ∧
      v + log (v/s)/2 ≤ n*log 2 ∧ n*log 2 < v + log (v/s)/2 + log 2 ∧
      (2:ℝ)^n ≤ costConstant M B * exp w * (1 + √(w-(x+y))) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨k,hsw,hws,halt⟩ := choose_exit hx hy hz hzy hw hq hu0 huw
  let s := u*2^k
  let v := strictPrice x y (z + pad k B s)
  let H := shiftAllowance M B
  have hH : 0 ≤ H := by unfold H shiftAllowance; positivity
  have hs : 0 < s := by unfold s; positivity
  have hw0 : 1 ≤ w := by linarith
  have hg : 0 ≤ w-(x+y) := by rw [hw]; exact sub_nonneg.mpr (gap_nonneg hx hy hz)
  have hv : w ≤ v := by
    have hp : 0 ≤ pad k B s := by unfold pad; split <;> positivity
    exact hw.le.trans (price_mono hx hy hz hq (by linarith : z ≤ z + pad k B s))
  have hv' : v ≤ w + H := by
    by_cases hk : k = 0
    · simp only [v, pad, ite_eq_left hk, add_zero, ← hw]; exact le_add_of_nonneg_right hH
    · simp only [v, pad, ite_eq_right hk]
      refine price_of_shift hx hy hz hw hs (by unfold s; linarith)
        hB ?_ (halt.resolve_left hk)
      exact hw.le.trans (price_comparable hx hy hz hyx hM hq)
  have hvs : s ≤ v := by unfold s; linarith
  have hb := ceiling_budget hs hvs
  refine ⟨k,hsw,halt,hv,hv',hb.1,hb.2.1, hb.2.2.trans ?_⟩
  calc
    _ ≤ 2 * exp (w+H) * (√(8*(1+H)) * (1+√(w-(x+y)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (exp_monotone hv') (by norm_num))
        (sqrt_factor hw0 hs hH hg hv' hws) (sqrt_nonneg _) (by positivity)
    _ = _ := by rw [exp_add]; unfold H costConstant; ring

end BorderRank.Steering
