import BorderRank.OAILimit
import OAI.LinearAlgebra.MatrixExponent.Prices.Chord

/-! # A compatible atlas from the atlases on residue fields -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open OAI.LinearAlgebra.MatrixExponent.Spectral OAI.LinearAlgebra.MatrixExponent.Prices
open Filter Topology
namespace BorderRank.OAI.Tower
open scoped Classical
variable {F : Type} [Field F] (P : Tower F) {X : Type} [PseudoMetricSpace X]
  (A : ∀ n, Atlas (P.K n) X) {S T : Type} [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]

def price [Nonempty S] (x : S → X) (U : Tensor F S) :=
  limUnder (L F) (fun n => (A n).price x (P.image n U))

theorem valid [Nontrivial S] (x : S → X) :
    (∃ D, P.price A x ∈ Tensor.ordinary F S D) ∧
    ∀ U, Tendsto (fun n => (A n).price x (P.image n U)) (L F) (𝓝 (P.price A x U)) := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : S × S => dist (x i.1) (x i.2))).bddAbove
  have hd (i j) : dist (x i) (x j) ≤ b := hb ⟨(i,j),rfl⟩
  obtain ⟨q,hq,t⟩ := P.ordinary (b*Fintype.card S) (fun n => (A n).price x)
    (fun n => (A n).bounded x hd)
  have e : P.price A x = q := funext fun U => (t U).limUnder_eq
  rw [e]
  exact ⟨⟨_,hq⟩,t⟩

variable [Nonempty S] [Nonempty T]

theorem placement (x : T → X) (f : S → T) (U : Tensor F S) :
    (fun n => (A n).price x (P.image n (Tensor.place f U))) =ᶠ[L F]
      (fun n => (A n).price (x ∘ f) (P.image n U)) := by
  filter_upwards [eventually (P.image_place f U)] with n h
  exact (congrArg ((A n).price x) h).trans (congrFun ((A n).place x f) _).symm

theorem tendsto_price (x : S → X) (U : Tensor F S) :
    Tendsto (fun n => (A n).price x (P.image n U)) (L F) (𝓝 (P.price A x U)) := by
  let _ := Atlas.sum_nontrivial S S
  let y := Sum.elim x x
  apply tendsto_nhds_limUnder
  exact ⟨_, ((P.valid A y).2 (Tensor.place Sum.inl U)).congr' (P.placement A y Sum.inl U)⟩

def atlas : Atlas F X where
  price x := P.price A x
  valid x := (P.valid A x).1
  wire x i j := by
    apply tendsto_nhds_unique (P.tendsto_price A x _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually (P.image_wire i j)] with n hn
    rw [hn,(A n).wire]
  place x f := by
    funext U
    exact tendsto_nhds_unique (P.tendsto_price A (x ∘ f) U)
      ((P.tendsto_price A x _).congr' (P.placement A x f U))

end BorderRank.OAI.Tower
