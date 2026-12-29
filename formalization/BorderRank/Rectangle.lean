import BorderRank.TripodATG
import BorderRank.Flattening
import BorderRank.Batch

/-! The every-shape theorem, including the flat branch. The price P is
expressed by the closed rectangular exponent formula in Section 4. -/
namespace BorderRank
noncomputable section
open Real Tripod
universe u
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type u} [Field K]

theorem rotate (K : Type u) [Field K] (r a b c : ℕ) :
    br (batch r (mm K b c a)) ≤ br (batch r (mm K a b c)) := by
  have d := (realizes (batch r (mm K a b c))).xy.yz
  apply br_le
  refine Deg.trans ?_ (d.trans ?_)
  · refine Deg.select (fun i => i) (fun j => j) (fun k => k) ?_
    intro i j k
    simp only [Tensor.xy,Tensor.yz,unitTensor]
    split_ifs <;> grind
  refine Deg.select (fun i => i) (fun j => (j.1,j.2.2,j.2.1)) (fun k => (k.1,k.2.2,k.2.1)) ?_
  intro i j k
  simp only [Tensor.xy,Tensor.yz,unitTensor,mm]
  split_ifs <;> grind

theorem rotate_eq (K : Type u) [Field K] (r a b c : ℕ) :
    br (batch r (mm K b c a)) = br (batch r (mm K a b c)) :=
  le_antisymm (rotate K r a b c) ((rotate K r c a b).trans (rotate K r b c a))

theorem flatten_ab (K : Type u) [Field K] (r a b c : ℕ) (hc : 0 < c) :
    r * (a*b) ≤ br (batch r (mm K a b c)) := by
  rw [← rotate_eq K r a b c,Nat.mul_comm a b]
  exact flatten_ac K r b c a hc

theorem flatten_bc (K : Type u) [Field K] (r a b c : ℕ) (ha : 0 < a) :
    r * (b*c) ≤ br (batch r (mm K a b c)) := by
  rw [← rotate_eq K r a b c]
  exact flatten_ab K r b c a ha

/-- The first two log sides are the long sides. -/
def logPrice (a b c : ℕ) : ℝ :=
  if log (a:ℝ) * log b < log c * (log a + log b) then
    curve (log c) (log a) (log b)
  else log a + log b

def factor (P D : ℝ) (r : ℕ) := min (log (P/D)) (log P / (1+log r))

/-- A simultaneous spectrum and the rectangular exponent input. -/
structure Geometry (K : Type u) [Field K] where
  rank : Exponent K
  point : ∀ h : Arms, Contact K h
  site : ∀ h : Arms, Cycle.Atlas (point h)
  li : ∀ (h : Arms) (i : Fin 3), (point h).Li i

theorem contact_formula {h : Arms} (s : Contact K h) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    log (s.f (mm K a b c)) = h.X * (log a+log b) + h.Y * (log c+log b) +
      h.Z * (log c + log a) := by
  rw [s.mm_price,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_rpow (by positivity),log_rpow (by positivity)]
  ring

theorem min_loss (h : Arms) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    {w b a : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (ha : w ≤ a) :
    min (h.t^2*w) (w/(1+b)) / 10 ≤ a / (1/h.A^2+b) := by
  let q := min (h.t^2*w) (w/(1+b))
  have c : 0 < h.A := h.Apos
  have d : 0 ≤ q := le_min (by positivity) (by positivity)
  have i : q/h.A^2 ≤ 9*w := by
    rw [div_le_iff₀ (by positivity)]
    apply (min_le_left _ _).trans
    have e := pow_le_pow_left₀ h.tpos.le (h.t_le_three_A hu hv) 2
    linarith only [mul_le_mul_of_nonneg_right e hw]
  have j : q*(1+b) ≤ w := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  change q/10 ≤ _
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_add,mul_one_div]
  linarith

theorem price_ge_one {h : Arms} (s : Contact K h) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 ≤ s.f (mm K a b c) := by
  have u : 1 ≤ s.f (mm K 1 1 1) := by rw [s.xy]; simp
  exact u.trans (s.mono (mm_crop K ha hb hc))


theorem every_shape :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K] [Infinite K], Geometry K →
    ∀ a b c r : ℕ, 0 < c → c ≤ a → c ≤ b → 0 < r →
      let P := exp (logPrice a b c)
      r * P * (1+l * factor P (a*b:ℝ) r)^((1:ℝ)/11550) ≤ br (batch r (mm K a b c)) := by
  obtain ⟨lam,hlam,hs⟩ :=
    strict_conversion.{max 1 u} exp_pos_tripod escapeFactor_pos labelFactor_pos
  refine ⟨lam/10,by positivity,?_⟩
  intro K _ _ G a b c r hc ca cb hr
  have ha := hc.trans_le ca
  have hb := hc.trans_le cb
  have pa : (0:ℝ) < a := by positivity
  have pb : (0:ℝ) < b := by positivity
  have pc : (0:ℝ) < c := by positivity
  have pr : (0:ℝ) < r := by positivity
  have a₀ := log_natCast_nonneg a
  have b₀ := log_natCast_nonneg b
  have r₀ := log_natCast_nonneg r
  dsimp only [logPrice]
  split
  next st =>
    have c₀ : 0 < log (c:ℝ) := by
      by_contra! v
      exact st.not_ge ((mul_nonpos_of_nonpos_of_nonneg v
        (add_nonneg a₀ b₀)).trans (mul_nonneg a₀ b₀))
    obtain ⟨h,hu,hv,hf,hg⟩ := strict_shape c₀
      (log_le_log pc (by exact_mod_cast ca)) (log_le_log pc (by exact_mod_cast cb)) st
    let s := G.point h
    have fy := price_ge_one s ha hb hc
    have y : 0 < s.f (mm K a b c) := by linarith
    have e := (contact_formula s ha hb hc).trans hf
    rw [← e,exp_log y]
    have f : factor (s.f (mm K a b c)) (a*b:ℝ) r =
        min (h.t^2*log (s.f (mm K a b c))) (log (s.f (mm K a b c))/(1+log r)) := by
      rw [factor,log_div y.ne' (by positivity),log_mul pa.ne' pb.ne',e,hg]
    rw [f,mul_comm ((r:ℝ)*s.f _)]
    have comp := s.strict hu hv (shiftRuns s G.rank (G.site h).placement hu hv)
      (labels s (G.li h)) hs hr fy (s.mm_gap ha hb hc)
    apply (le_div_iff₀ (by positivity)).mp
    apply le_trans _ comp
    have hw := log_nonneg fy
    have lt : log (s.f (mm K a b c)) ≤ log ((br (batch r (mm K a b c)):ℝ) / r) := by
      apply log_le_log y
      apply (le_div_iff₀ pr).mpr
      rw [mul_comm,← s.copies]
      exact s.le_br _
    let q := min (h.t^2*log (s.f (mm K a b c))) (log (s.f (mm K a b c))/(1+log r))
    have nn : 0 ≤ q := le_min (by positivity) (by positivity)
    apply le_trans (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1 + lam/10*q from le_add_of_nonneg_right (by positivity)) exponent_gt.le)
    apply Real.rpow_le_rpow (by positivity) _ exp_pos_tripod.le
    linarith only [mul_le_mul_of_nonneg_left (min_loss h hu hv hw r₀ lt) hlam.le]
  next =>
    rw [Real.exp_add,exp_log pa,exp_log pb]
    have h : factor (a*b:ℝ) (a*b:ℝ) r = 0 := by
      rw [factor,div_self (by positivity),log_one,log_mul pa.ne' pb.ne',min_eq_left (by positivity)]
    rw [h,mul_zero,add_zero,Real.one_rpow,mul_one]
    exact_mod_cast flatten_ab K r a b c hc

end
end BorderRank
