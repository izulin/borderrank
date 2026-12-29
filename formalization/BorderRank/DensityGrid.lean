import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import BorderRank.Characteristic

/-! # The two grids of Appendix H and their volume estimates -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Exceptional
open MeasureTheory Real Filter Set
open scoped Classical
variable {E I : Type} [MeasureSpace E]

structure Grid (E I : Type) [MeasureSpace E] [MetricSpace E] where
  dim : ℕ
  bounds : dim = 1 ∨ dim = 2
  region : ℝ → Set E
  codes : ℝ → ℝ → Finset I
  code : ℝ → E → I
  cell : ℝ → I → Set E
  valid : ∀ {L t : ℝ}, 0 < t → ∀ x ∈ region L, code t x ∈ codes L t ∧ x ∈ cell t (code t x)
  count : ∀ {L t : ℝ}, 0 ≤ L → 0 < t → t ≤ 1 → ((codes L t).card:ℝ) ≤ ((L+1)/t)^dim
  diameter : ∀ {t : ℝ}, 0 < t → ∀ i, ∀ x ∈ cell t i, ∀ y ∈ cell t i, dist x y ≤ t
  volume : ∀ {t : ℝ}, 0 < t → ∀ i, MeasureTheory.volume (cell t i) ≤ ENNReal.ofReal (t^dim)

def index (t x : ℝ) := ⌊x/t⌋₊
def room (L t : ℝ) := Finset.range (⌊L/t⌋₊+1)
def interval (t : ℝ) (i : ℕ) := Icc ((i:ℝ)*t) (i*t+t)

theorem valid {t L : ℝ} (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc 0 L) :
    index t x ∈ room L t ∧ x ∈ interval t (index t x) := by
  have h := (Nat.floor_le (div_nonneg hx.1 ht.le))
  have h' := Nat.lt_floor_add_one (x/t)
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right hx.2 ht.le))), (le_div_iff₀ ht).mp h,?_⟩
  simpa [index,add_mul] using ((div_lt_iff₀ ht).mp h').le

theorem rooms {L t : ℝ} (hl : 0 ≤ L) (ht : 0 < t) (hu : t ≤ 1) :
    ((room L t).card:ℝ) ≤ (L+1)/t := by
  rw [room,Finset.card_range,Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add (Nat.floor_le (div_nonneg hl ht.le)) ((one_le_div ht).mpr hu)

theorem diameter (t : ℝ) (i : ℕ) (x : ℝ) (hx : x ∈ interval t i)
    (y : ℝ) (hy : y ∈ interval t i) : dist x y ≤ t := by
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem interval_vol (t : ℝ) (i : ℕ) : volume (interval t i) = ENNReal.ofReal t := by
  rw [interval,Real.volume_Icc,add_sub_cancel_left]

def line : Grid ℝ ℕ where
  dim := 1
  bounds := .inl rfl
  region L := Icc 0 L
  codes := room
  code := index
  cell := interval
  valid := valid
  count := fun hl ht hu => by rw [pow_one];exact rooms hl ht hu
  diameter := fun _ => diameter _
  volume := fun _ i => by rw [interval_vol,pow_one]

def plane : Grid (ℝ × ℝ) (ℕ × ℕ) where
  dim := 2
  bounds := .inr rfl
  region L := Icc 0 L ×ˢ Icc 0 L
  codes L t := (room L t) ×ˢ (room L t)
  code t p := (index t p.1,index t p.2)
  cell t p := interval t p.1 ×ˢ interval t p.2
  valid := by
    intro L t ht p hp
    obtain ⟨ha,hb⟩ := valid ht p.1 hp.1
    obtain ⟨hc,hd⟩ := valid ht p.2 hp.2
    exact ⟨Finset.mem_product.mpr ⟨ha,hc⟩,hb,hd⟩
  count := by
    intro L t hl ht hu
    rw [Finset.card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) (rooms hl ht hu) 2
  diameter := by
    intro t ht i p hp q hq
    rw [Prod.dist_eq]
    exact max_le (diameter _ _ _ hp.1 _ hq.1) (diameter _ _ _ hp.2 _ hq.2)
  volume := by
    intro t ht i
    change ((volume : Measure ℝ).prod volume) _ ≤ _
    rw [Measure.prod_prod,interval_vol,interval_vol,sq,ENNReal.ofReal_mul ht.le]

theorem mass {s : Set E} (f : I → Set E) (c : Finset I)
    (cover : ∀ x ∈ s, ∃ i ∈ c, x ∈ f i) {a b : ℝ}
    (size : (c.card:ℝ) ≤ a) (hb : 0 ≤ b)
    (each : ∀ i ∈ c, volume (f i) ≤ ENNReal.ofReal b) :
    volume s ≤ ENNReal.ofReal (a*b) := by
  have h : s ⊆ ⋃ i ∈ c, f i := fun x hx => by
    obtain ⟨i,hi,hx⟩ := cover x hx
    exact mem_iUnion₂.mpr ⟨i,hi,hx⟩
  refine (measure_mono h).trans ((measure_biUnion_finset_le c f).trans
    ((Finset.sum_le_sum each).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right size hb)

theorem ae_rare {events : ℕ → Set E} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop, volume (events k) ≤ ENNReal.ofReal (C/((k:ℝ)+1)^2)) :
    ∀ᵐ x ∂volume, ∀ᶠ k in atTop, x ∉ events k := by
  let f (k : ℕ) := C/((k:ℝ)+1)^2
  have hp (k : ℕ) : 0 ≤ f k := by unfold f;positivity
  have hs : Summable f := by
    apply summable_of_sum_range_le hp (c := 2*C)
    intro n
    let g (i : ℕ) := 2*C/((i:ℝ)+1)
    have h₁ (i : ℕ) : f i ≤ g i - g (i+1) := by
      unfold f g
      push_cast
      field_simp
      linarith only [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) i)]
    apply le_trans (Finset.sum_le_sum (s:=Finset.range n) fun i _ => h₁ i)
    rw [Finset.sum_range_sub']
    have hn : 0 ≤ g n := by unfold g;positivity
    exact (sub_le_self _ hn).trans_eq (by simp [g])
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let a (k : ℕ) := if N ≤ k then events k else ∅
  have hu (k : ℕ) : volume (a k) ≤ ENNReal.ofReal (f k) := by
    unfold a
    split
    next he => exact hN k he
    simp
  have hv : (∑' k, volume (a k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hu)
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hv] with x hx
  filter_upwards [hx,eventually_ge_atTop N] with k hk h
  simpa [a,h] using hk

end BorderRank.Exceptional
