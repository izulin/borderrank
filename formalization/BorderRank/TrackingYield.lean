import BorderRank.TrackingTranslation

/-! Combining stopping and packet sharing. The number of translations
is small enough to absorb the rounding charges uniformly in the cap. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tracking.Region
open Real Steering Tripod Tripod.Sharing Finset
open scoped Classical
universe u
variable {F : Type u} [Field F] {α Q : ℝ} {M d J B : ℕ} {b : ℕ → ℕ}
    (w : Region F α M d J b)

theorem sum_yields [Infinite F]
    (li : ∀ i, w.contact.Li i)
    (pb : 1 ≤ B) (bb : ∀ i, b i ≤ B)
    (big : (d:ℝ) ≤ w.a.k) (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2))
    (hD : finalCost Q d ≤ M) (hc : CheapStart M (2*d) (finalCost Q d)) :
    ∑ t ∈ w.band, yieldAt w.terrain M d (finalCost Q d) t ≤
      2*step α M B*(24*labelFactor) := by
  have pp := labelFactor_pos
  apply grouped _ _ (above_one B w.a.block) (by positivity)
  intro n t ht gap
  let s := w.contact
  let C := square F (catalyst M)
  let R := span α M*B
  let T (i) := mm F w.length w.length (w.outWidth (t i))
  have bound : ∑ i, w.batches i ≤ R :=
    (sum_le_sum (s:=univ) (f:=w.batches) (g:=fun _ => B) (fun i _ => bb _)).trans
      (by simpa using Nat.mul_le_mul_right B w.a.fewer.le)
  have rpos (i : Fin w.a.count) :
      0 < br (batch (w.batches i) (input F α (J+1+i.val))) := by
    apply (Nat.cast_pos (α:=ℝ)).mp
    rw [input_cost]
    exact cost_pos _ _ _ (w.pay _)
  have pR : 0 < R := Nat.mul_pos w.a.block.span_pos pb
  have cv (i) : ∃ r, Conv r C R ((T i).prod C) ∧
      yieldAt w.terrain M d (finalCost Q d) (t i)/6 ≤ R*s.f (T i)/r := by
    obtain ⟨lim,a,U,m,pa,cap,run,fit,total⟩ := w.issue (ht i) big hp thin hD hc
    exact collect s (fun j => input F α (J+1+j.val)) U w.batches m
      pa pR lim bound rpos run fit cap total
  choose r hr hy using cv
  have pl : 0 < w.length := Nat.ceil_pos.mpr (exp_pos _)
  have pc : 0 < catalyst M := by
    have := w.a.tape.pos
    unfold catalyst reserve readers
    positivity
  have z := packet_sum s li (s.mm_pos pc pc pc) (s.mm_gap pc pc pc) pl pl pR
    (fun i => w.outWidth (t i)) r (fun _ => Nat.ceil_pos.mpr (exp_pos _)) hr
    (fun i j e => w.spaced (ht i) (ht j) pb (gap i j e))
  have a := (sum_le_sum (s:=univ) (fun i _ => hy i)).trans z
  rw [← sum_div] at a
  linarith only [a]

theorem band_card : (w.band.card:ℝ) ≤ (M:ℝ)^2 := by
  let r : ℤ := 10^12*w.a.R
  have h : w.band ⊆ Icc (-r) r := by
    intro t ht
    rw [mem_Icc]
    unfold r
    exact_mod_cast (abs_le.mp (w.in_band.mp ht))
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  rw [Int.card_Icc]
  have p : 0 ≤ r + 1 - -r := by unfold r;omega
  rw [show ((r+1- -r).toNat:ℝ)=((r+1- -r:ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg p]
  unfold r
  push_cast
  have m : (1:ℝ) ≤ M := by exact_mod_cast w.a.block.large
  linarith only [w.roomR,w.roomM,w.largeR,le_self_pow₀ m (by decide : 2 ≠ 0)]

theorem reward_bounds [Infinite F]
    (li : ∀ i, w.contact.Li i)
    (pb : 1 ≤ B) (bb : ∀ i, b i ≤ B)
    (big : (d:ℝ) ≤ w.a.k) (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2))
    (hD : finalCost Q d ≤ M) (hc : CheapStart M (2*d) (finalCost Q d)) :
    efficiency (finalCost Q d) (2*d) *
      (Terrain.proportion ((1-α)/4) d/w.a.k * w.terrain.total 0 w.a.R) ≤
      step α M B * (1+48*labelFactor) := by
  have h := w.sum_yields li pb bb big hp thin hD hc
  simp only [yieldAt,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have v := w.ready.returned d
  have ml : 0 < (M:ℝ) := by exact_mod_cast w.a.block.large
  have c : (w.band.card:ℝ)*(1/(M:ℝ)^2) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact w.band_card
  apply le_trans (mul_le_mul_of_nonneg_left v (eff_pos (finalCost_pos hp d) (2*d)).le)
  rw [zero_add]
  change efficiency (finalCost Q d) (2*d) *
    (∑ t ∈ w.band, w.terrain.reward d (2*d) 0 origin t) ≤ _
  linarith only [h,c,above_one B w.a.block]

end BorderRank.Tracking.Region
