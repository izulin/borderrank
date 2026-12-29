import BorderRank.OAICast
import OAI.LinearAlgebra.MatrixExponent.Prices.Space

/-!
# Passing ordinary tensor prices over finite residue fields to the original field

Use one ultrafilter extending the tail filter for all placements. The number
of terms of a representative bounds its value independently of the field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open OAI.LinearAlgebra.MatrixExponent.Spectral
open Filter Topology Real
namespace BorderRank.OAI.Tower
open scoped Classical
variable {F : Type} [Field F] (P : Tower F) {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

def lift (f : ∀ n, Tensor (P.K n) S →+* ℝ) (A : Tensor F S) :=
  limUnder (Ultrafilter.of (atTop : Filter (Finset F)) : Filter (Finset F)) fun n => f n (P.image n A)

abbrev L (F : Type) := (Ultrafilter.of (atTop : Filter (Finset F)) : Filter (Finset F))

omit [Field F] in
theorem eventually {p : Finset F → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in L F, p n :=
  h.filter_mono (Ultrafilter.of_le _)

omit [Field F] in
theorem converges {v : Finset F → ℝ} {a b : ℝ} (h : ∀ n, v n ∈ Set.Icc a b) :
    Tendsto v (L F) (𝓝 (limUnder (L F) v)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds'
    ((Ultrafilter.of atTop).map v) (Filter.mem_map.mpr (Eventually.of_forall h))
  exact ⟨x,hx⟩

variable (f : ∀ n, Tensor (P.K n) S →+* ℝ) (hf : ∀ n, Monotone (f n))

omit [DecidableEq S] in
include hf in
theorem lifted (A : Tensor F S) :
    Tendsto (fun n => f n (P.image n A)) (L F) (𝓝 (P.lift f A)) := by
  apply converges (a:=0) (b:=Fintype.card (Quotient.out A).term)
  exact fun n => ⟨by simpa only [map_zero] using hf n (Tensor.zero_le (P.image n A)),
    by simpa only [map_natCast] using hf n (P.bound A n)⟩

def morphism (hf : ∀ n, Monotone (f n)) : Tensor F S →+* ℝ where
  toFun := P.lift f
  map_zero' := by
    apply tendsto_nhds_unique (P.lifted f hf _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually (P.image_zero (S:=S))] with n hn
    simp [hn]
  map_one' := by
    apply tendsto_nhds_unique (P.lifted f hf _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually (P.image_one (S:=S))] with n hn
    simp [hn]
  map_add' A B := by
    apply tendsto_nhds_unique (P.lifted f hf _)
    apply ((P.lifted f hf A).add (P.lifted f hf B)).congr'
    filter_upwards [eventually (P.image_add A B)] with n hn
    simp [hn]
    exact ((f n).map_add _ _).symm
  map_mul' A B := by
    apply tendsto_nhds_unique (P.lifted f hf _)
    apply ((P.lifted f hf A).mul (P.lifted f hf B)).congr'
    filter_upwards [eventually (P.image_mul A B)] with n hn
    simp [hn]
    exact ((f n).map_mul _ _).symm

theorem mono : Monotone (P.morphism f hf) := by
  intro A B h
  apply le_of_tendsto_of_tendsto (P.lifted f hf A) (P.lifted f hf B)
  exact (eventually (P.image_le h)).mono fun n hn => hf n hn

theorem values (A : Tensor F S) {d : Finset F → ℝ} {c : ℝ} (hd : Tendsto d (L F) (𝓝 c)) :
    Tendsto (fun n => Tensor.values (d n) (f n) (P.image n A)) (L F)
      (𝓝 (Tensor.values c (P.morphism f hf) A)) := by
  by_cases h : A = 0
  · subst A
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually (P.image_zero (S:=S))] with n hn
    simp [hn,Tensor.values]
  have hp : 0 < P.morphism f hf A :=
    zero_lt_one.trans_le (Tensor.value_one_le (P.mono f hf) h)
  exact hd.mul (((P.lifted f hf A).log hp.ne').div_const _)

theorem ordinary (D : ℝ) (p : ∀ n, Tensor (P.K n) S → ℝ)
    (h : ∀ n, p n ∈ Tensor.ordinary (P.K n) S D) :
    ∃ q ∈ Tensor.ordinary F S D, ∀ A, Tendsto (fun n => p n (P.image n A)) (L F) (𝓝 (q A)) := by
  choose d hd f hf he using h
  have hc := converges hd
  refine ⟨Tensor.values (limUnder (L F) d) (P.morphism f hf),
    ⟨_,isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall hd),_,P.mono f hf,rfl⟩,fun A => ?_⟩
  simp_rw [he]
  exact P.values f hf A hc

end BorderRank.OAI.Tower
