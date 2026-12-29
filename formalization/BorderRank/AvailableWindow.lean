import BorderRank.AvailableRemaining
import BorderRank.AvailableTransition

/-! # The signed transition parameter

Ceiling the middle dimension adds at most log 2 to its natural
logarithm. This makes the conversion to the signed distance in
Appendix J uniform, even when the exponent varies with N. -/
noncomputable section
namespace BorderRank
open Real Tripod Tripod.Capped.Rect Filter Density
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u
namespace Manuscript

def scale := √(2 * log 2)

theorem scale_pos : 0 < scale := by
  unfold scale
  have : 0 < log 2 := log_pos (by norm_num)
  positivity

theorem width_bounds {N : ℕ} {β : ℝ} (hn : 1 < N) (hp : 0 < β) (hb : β ≤ 1) :
    let k := ⌈(N:ℝ)^β⌉₊
    0 < k ∧ k ≤ N ∧ log N * β ≤ log k ∧ log k ≤ log N * β + log 2 := by
  intro k
  have ph : 1 < (N:ℝ) := by exact_mod_cast hn
  have pn : 0 < (N:ℝ) := by positivity
  have pt : 0 < (N:ℝ)^β := by positivity
  have lo : (N:ℝ)^β ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) ≤ (N:ℝ)^β * 2 := by
    linarith only [Nat.ceil_lt_add_one pt.le,one_le_rpow ph.le hp.le]
  have pk : 0 < k := Nat.ceil_pos.mpr pt
  have kn : k ≤ N := Nat.ceil_le.mpr <| (rpow_le_rpow_of_exponent_le ph.le hb).trans_eq (rpow_one _)
  refine ⟨pk,kn,?_,?_⟩
  · have e := log_le_log pt lo
    rw [log_rpow pn,mul_comm] at e
    exact e
  have e := log_le_log (by positivity : (0:ℝ) < k) hi
  rw [log_mul pt.ne' (by norm_num),log_rpow pn,mul_comm β] at e
  exact e

theorem distance_eq {N : ℕ} (hn : 1 < N) (β : ℝ) :
    let x := log N
    x*β = x*x/(x+x) + scale*t N β*x/√(x+x) := by
  intro x
  have px : 0 < x := log_pos (by exact_mod_cast hn)
  have pl : 0 < log 2 := log_pos (by norm_num)
  have q : scale*√(logSize N) = √(x+x) := by
    rw [scale,← sqrt_mul (by positivity),logSize,show log N=x from rfl]
    congr 1; field_simp; ring
  rw [t,mul_left_comm scale,← mul_assoc,show (β-1/2)*scale*√(logSize N) =
    (β-1/2)*√(x+x) by rw [mul_assoc,q]]
  field_simp
  ring

theorem price_rounded {N : ℕ} {β : ℝ} (hn : 1 < N) (hp : 0 < β) (hb : β ≤ 1) :
    let k := ⌈(N:ℝ)^β⌉₊
    log N * price 1 1 β ≤ logPrice N N k := by
  intro k
  have px : 0 < log N := log_pos (by exact_mod_cast hn)
  obtain ⟨pk,kn,hz,_⟩ := width_bounds hn hp hb
  have pz : 0 < log k := (mul_pos px hp).trans_le hz
  have hl := log_le_log (by positivity : 0 < (k:ℝ)) (Nat.cast_le.mpr kn)
  have eq : logPrice N N k = price (log N) (log N) (log k) := by
    rw [price_sorted px px pz hl hl,logPrice]
    split
    · unfold curve
      ring
    rfl
  rw [eq,price_sorted zero_lt_one zero_lt_one hp hb hb]
  split
  next e =>
    obtain ⟨h,_,ht⟩ := axes_contact (a:=1) (b:=1) (c:=β)
      ⟨zero_lt_one,zero_lt_one,hp,by linarith,by linarith,e⟩
    linarith only [tangent_sorted px px pz hl hl h,
      congrArg (fun z => z * log N) ht,
      mul_le_mul_of_nonneg_left hz h.Ypos.le,mul_le_mul_of_nonneg_left hz h.Zpos.le]
  rw [price_sorted px px pz hl hl]
  split
  · unfold curve
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (log N * log N - 2 * log N * log k)]
  ring_nf
  exact le_rfl

theorem price_ideal {N : ℕ} {β : ℝ} (hn : 1 < N) (hp : 0 < β) (hb : β ≤ 1) :
    (N:ℝ)^price 1 1 β ≤ exp (logPrice N N ⌈(N:ℝ)^β⌉₊) := by
  rw [rpow_def_of_pos (by positivity : 0 < (N:ℝ))]
  exact exp_le_exp.mpr (price_rounded hn hp hb)

theorem rotate_width (K : Type u) [Field K] (N k : ℕ) :
    borderRank (mm K N k N) = borderRank (mm K N N k) := by
  rw [borderRank_mm,borderRank_mm,← br_one,rotate_eq _ 1 N N k,br_one]

theorem price_excess {N : ℕ} {β : ℝ} (hn : 1 < N) (hp : 0 < β) (hb : β ≤ 1) :
    let k := ⌈(N:ℝ)^β⌉₊
    max (t N β) 0 ^ 2 * log 2 ≤ logPrice N N k - (log N + log N) := by
  intro k
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have q := transition_formula hp hb hn
  rw [logSize,← mul_div_assoc,div_eq_iff p2.ne'] at q
  have z := mul_le_mul_of_nonneg_right (le_div_iff₀ hp |>.mpr
    (mul_le_of_le_one_right (sq_nonneg (max (t N β) 0)) hb)) p2.le
  linarith only [z,q,price_rounded hn hp hb]

end Manuscript
open Manuscript

theorem Available.gap_window (av : Available) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {K : Type u} [Field K], ∀ β : ℝ, 0 < β → β ≤ 1 → -ε ≤ t N β →
        (1+δ)*(N:ℝ)^price 1 1 β ≤ borderRank (mm K N ⌈(N:ℝ)^β⌉₊ N) := by
  obtain ⟨ε,δ,p,q,h⟩ := av.threshold_rect.{u}
  obtain ⟨W,hw⟩ := h 1 le_rfl
  have ps := scale_pos
  refine ⟨ε/scale,δ,by positivity,q,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (W/2))] with N hn nw
  intro K _ β hp hb ht
  have px : 0 < log N := log_pos (by exact_mod_cast hn)
  change W/2 ≤ log N at nw
  obtain ⟨pk,kn,hz,_⟩ := width_bounds hn hp hb
  rw [rotate_width]
  refine (mul_le_mul_of_nonneg_left (price_ideal hn hp hb) (by positivity)).trans
    (hw _ _ _ pk kn hn le_rfl (by simp) (by linarith) (le_trans ?_ hz))
  have e : -ε ≤ scale*t N β := by
    rw [mul_comm,← div_le_iff₀ ps,neg_div]
    exact ht
  rw [distance_eq hn β]
  rw [sub_eq_add_neg,← neg_div,← neg_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e px.le)
    (sqrt_nonneg _))

/-- Above the window, any prescribed factor is eventually forced
uniformly when t tends to infinity and the batch has subpolynomial size. -/
theorem Available.large_window (av : Available) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {K : Type u} [Field K] (N r : ℕ) (β : ℝ),
      1 < N → 1 ≤ r → 0 < β → β ≤ 1 → D ≤ t N β → D*(1+log r) ≤ log N →
        B * (r * (N:ℝ)^price 1 1 β) ≤
          borderRank (batch r (mm K N ⌈(N:ℝ)^β⌉₊ N)) := by
  obtain ⟨l,hl,h⟩ := av.all_batches.{u}
  have inc : Tendsto (fun x : ℝ => 1+x*l) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_id.atTop_mul_const hl)
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/11550)).comp
    inc
  obtain ⟨D,e,p⟩ := ((grow.eventually (eventually_ge_atTop B)).and
    (eventually_ge_atTop 2)).exists
  change B ≤ (1+D*l)^((1:ℝ)/11550) at e
  refine ⟨D,by linarith,?_⟩
  intro K _ N r β hn hr hp hb ht cap
  let k := ⌈(N:ℝ)^β⌉₊
  let P := exp (logPrice N N k)
  have px : 0 < log N := log_pos (by exact_mod_cast hn)
  have pr := log_natCast_nonneg r
  have p2 := Capped.half_lower
  obtain ⟨pk,kn,_,_⟩ := width_bounds hn hp hb
  have d : D ≤ logPrice N N k - (log N + log N) := by
    refine le_trans ?_ (price_excess hn hp hb)
    have m := ht.trans (le_max_left (t N β) 0)
    have q := mul_le_mul_of_nonneg_right p2 (sq_nonneg (max (t N β) 0))
    nlinarith only [m,p,q,sq_nonneg (max (t N β) 0 - 1)]
  have f : D ≤ factor P ((N:ℝ)*N) r := by
    rw [factor,le_min_iff]
    unfold P
    rw [log_div (exp_pos _).ne' (by positivity),log_mul (by positivity) (by positivity),
      log_exp,le_div_iff₀ (by positivity)]
    exact ⟨d,by linarith⟩
  rw [borderRank_batch,rotate_eq _ r N N k,← borderRank_batch]
  refine le_trans ?_ (h (K:=K) N N k r pk kn kn hr)
  rw [mul_comm B]
  refine le_trans (mul_le_mul_of_nonneg_left e (by positivity)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (price_ideal hn hp hb) (by positivity))
    (rpow_le_rpow (by positivity) (by linarith only [mul_le_mul_of_nonneg_left f hl.le])
      (by norm_num)) (by positivity) (by positivity)

namespace Manuscript

theorem shifted_rounding {N : ℕ} {β D : ℝ} (hn : 1 < N) (hp : 0 < β) (hb : β ≤ 1)
    (hx : 2 ≤ log N) (ht : t N β ≤ -((D+1)/scale)) :
    let x := log N
    log (⌈(N:ℝ)^β⌉₊:ℝ) ≤ x*x/(x+x)-D*x/√(x+x) := by
  intro x
  have px : 0 < x := log_pos (by exact_mod_cast hn)
  have pe : log 2 ≤ x/√(x+x) := by
    refine Capped.half_upper.trans ((one_le_div (by positivity)).mpr ?_)
    exact sqrt_le_iff.mpr ⟨px.le,by change 2 ≤ x at hx; nlinarith⟩
  have q : scale*t N β ≤ -(D+1) := by
    rw [mul_comm,← le_div_iff₀ scale_pos,neg_div]
    exact ht
  obtain ⟨_,_,_,he⟩ := width_bounds hn hp hb
  refine he.trans ?_
  change x * β + log 2 ≤ _
  have e := distance_eq hn β
  change x*β = x*x/(x+x) + scale*t N β*x/√(x+x) at e
  rw [e]
  have q' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q px.le) (sqrt_nonneg (x+x))
  rw [neg_mul,add_mul,one_mul,neg_div,add_div] at q'
  linarith only [q',pe]

/-- As t tends to minus infinity the border rank divided by N² tends
to one. The cutoff is independent of the field and the moving width. -/
theorem small_window (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {K : Type u} [Field K] (β : ℝ), 0 < β → β ≤ 1 → t N β ≤ -D →
        let R := (borderRank (mm K N ⌈(N:ℝ)^β⌉₊ N):ℝ)
        (N:ℝ)^2 ≤ R ∧ R ≤ (N:ℝ)^2*(1+ε) := by
  obtain ⟨c,W,pc,bound⟩ := threshold_tail.{u} 1 le_rfl
  let d := max 1 (256/ε/c)
  have pd : 1 ≤ d := le_max_left _ _
  have e : exp (-(c*d^2)) ≤ ε/256 := by
    have hl : 256/ε ≤ c*d := by
      rw [mul_comm,← div_le_iff₀ pc]
      exact le_max_right _ _
    have hi : d ≤ d^2 := by nlinarith
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hf : 256/ε ≤ exp (c*d^2) := by
      linarith only [hl,mul_le_mul_of_nonneg_left hi pc.le,add_one_le_exp (c*d^2)]
    linarith only [(div_le_iff₀ hε).mp hf]
  have ps := scale_pos
  refine ⟨(d+1)/scale,div_pos (by linarith) ps,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (max 2 (max W (256/ε))))] with N hn hw
  intro K _ β hp hb ht
  change max 2 (max W (256/ε)) ≤ log N at hw
  obtain ⟨hx,hq,hr⟩ := (show 2 ≤ log N ∧ W ≤ log N ∧ 256/ε ≤ log N from
    by simpa only [max_le_iff] using hw)
  obtain ⟨pk,kn,_,_⟩ := width_bounds hn hp hb
  obtain ⟨lo,hi⟩ := bound (K:=K) N N _ pk kn hn le_rfl (by simp) (by linarith)
    d pd (shifted_rounding hn hp hb hx ht)
  rw [rotate_width]
  have ph : 1/(log N+log N) ≤ ε/256 := by
    rw [div_le_div_iff₀ (by linarith : 0 < log N + log N) (by positivity)]
    linarith only [(div_le_iff₀ hε).mp hr,mul_nonneg (show 0 ≤ log N by linarith) hε.le]
  rw [sq]
  exact ⟨lo,hi.trans (mul_le_mul_of_nonneg_left (by linarith only [e,ph]) (by positivity))⟩

end Manuscript
end BorderRank
