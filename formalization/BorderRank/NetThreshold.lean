import BorderRank.NetTip

/-! Independent ordinary labels and a common name. The inner
sites and the reach of the name may differ on the three arms. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace BorderRank.Net.Bus
open OAI.LinearAlgebra.MatrixExponent Rectangle Finset Real Tripod Tripod.Moving
open scoped Classical
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S]
    {MX MY MZ : Type} [Fintype MX] [Fintype MY] [Fintype MZ] {J R : ℕ}
    {x y z : S → Bool} {a b c : ℝ} {u v w : Bool} {I : Format}
    {X : Fin J → (S → Fin R) → I.X → K} {Y : Fin J → (S → Fin R) → I.Y → K}
    {Z : Fin J → (S → Fin R) → I.Z → K}

def lengths (h : Arms) (x y z : S → Bool) (a b c : ℝ) (i : S) : Fin 3 → ℝ :=
  ![h.X*distance a (x i),h.Y*distance b (y i),h.Z*distance c (z i)]

omit [Fintype S] [DecidableEq S] in
theorem positive (h : Arms) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (i : S) :
    Minimum.Positive (lengths h x y z a b c i) := by
  have p (a : ℝ) (ha : 0 < a) (f : Bool) : 0 < distance a f := by
    cases f <;> simp [distance,ha]
  intro j
  fin_cases j
  · exact mul_pos h.Xpos (p _ pa _)
  · exact mul_pos h.Ypos (p _ pb _)
  · exact mul_pos h.Zpos (p _ pc _)

abbrev W (S : Type) (R : ℕ) := Three (S → Fin R)
def diag (K : Type) [Field K] (t : W S R) : K :=
  if t.1=t.2.1 ∧ t.2.1=t.2.2 then 1 else 0

def source (h : Arms) (r : S → Fin 3 → ℝ) (R : ℕ) : Chart Twig (W S R) :=
  labelAt (fun _ => Fin R) (fun i => Twig.mark (r i)) (Twig.mark (Bridge.marks h))

omit [DecidableEq S] in
theorem register (U : Prices.Atlas K Twig) (h : Arms) (pa : 0 < a) (ha : a ≤ 1)
    (pb : 0 < b) (hb : b ≤ 1) (pc : 0 < c) (hc : c ≤ 1)
    (hx : Local MX x u X) (hy : Local MY y v Y) (hz : Local MZ z w Z) :
    let A := (Chart.one Twig.origin (Fin J)).join (source h (lengths h x y z a b c) R)
    let D := three I (Twig.mark (Bridge.marks h))
    Relay U A D (fun i t => X t.1 t.2.1 i.1 * Y t.1 t.2.2.1 i.2.1 * Z t.1 t.2.2.2 i.2.2)
      (send MX h.X a u J/log 2 + send MY h.Y b v J/log 2 + send MZ h.Z c w J/log 2) := by
  intro A D
  have nam : ∀ i j, A.sees Twig.origin i j → i.1 = j.1 :=
    fun _ _ e => seeOne ((Chart.visible ..).mp e).1
  apply Relay.mul
  · apply Relay.mul
    · refine arm_tip 0 h.Xpos pa ha Prod.fst (fun t => t.2.1) Prod.fst
        nam (fun _ _ e => seeX (p:=Twig.mark (Bridge.marks h)) e) ?_ hx
      intro i j s e
      exact see0 ((Chart.visible ..).mp e).2 s rfl
    refine arm_tip 1 h.Ypos pb hb Prod.fst (fun t => t.2.2.1) (fun i => i.2.1)
      nam (fun _ _ e => seeY (p:=Twig.mark (Bridge.marks h)) e) ?_ hy
    intro i j s e
    exact see1 ((Chart.visible ..).mp e).2 s rfl
  refine arm_tip 2 h.Zpos pc hc Prod.fst (fun t => t.2.2.2) (fun i => i.2.2)
    nam (fun _ _ e => seeZ (p:=Twig.mark (Bridge.marks h)) e) ?_ hz
  intro i j s e
  exact see2 ((Chart.visible ..).mp e).2 s rfl

theorem contract (U : Prices.Atlas K Twig) (h : Arms) (pa : 0 < a) (ha : a ≤ 1)
    (pb : 0 < b) (hb : b ≤ 1) (pc : 0 < c) (hc : c ≤ 1)
    (hx : Local MX x u X) (hy : Local MY y v Y) (hz : Local MZ z w Z) :
    let T : Tensor K := ⟨I,fun i j k => ∑ q, ∑ t, X q t i * Y q t j * Z q t k⟩
    U.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T) ≤
      (source h (lengths h x y z a b c) R).cost U (diag K) +
        (send MX h.X a u J/log 2 + send MY h.Y b v J/log 2 + send MZ h.Z c w J/log 2) := by
  intro T
  rw [← cost_three]
  have t := cost_join (Chart.one Twig.origin (Fin J))
    (source h (lengths h x y z a b c) R) U (fun _ => (1:K)) (diag K)
  rw [cost_one,zero_add] at t
  refine ((register U h pa ha pb hb pc hc hx hy hz).cost ?_).trans (add_le_add t le_rfl)
  intro i
  simp [T,flat,Fintype.sum_prod_type,pair,diag,ite_and,mul_ite]

end BorderRank.Net.Bus
