import BorderRank.NetBundle
import BorderRank.NetOrder

/-!
# Price of a diagonal shared by any finite set of sites on three arms

Convexity permits moving one site at a time to an endpoint of its arm.
At the endpoints three wires from the center supply one common label.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Real Finset Tripod Tripod.Cycle
open Rectangle (Twig)
open scoped Classical
variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

def tips (h : Arms) : Option (Fin 3) → Twig
  | none => Twig.origin
  | some i => positions h 1 1 i

theorem tip_radius (h : Arms) (i : Fin 3) :
    (tips h (some i)).radius = Bridge.marks h i := by
  simp [tips,Twig.radius,positions,max_eq_left (Bridge.marks_pos h i).le]

def spoke (K : Type) [Field K] (i : Fin 3) :=
  Spectral.Tensor.wire K none (some i) 2

theorem spokes (K : Type) [Field K] :
    (2 : Spectral.Tensor K (Option (Fin 3))) ≤ spoke K 0 * (spoke K 1 * spoke K 2) := by
  have l := Spectral.Tensor.shared_join K (U := {none,some (0 : Fin 3)})
    (V := {none,some 1,some 2}) (c := none) (by simp) (by simp) 2
  have m := Spectral.Tensor.shared_join K (U := {none,some (1 : Fin 3)})
    (V := {none,some 2}) (c := none) (by simp) (by simp) 2
  rw [show ({none,some (0 : Fin 3)} : Finset _) ∪ {none,some 1,some 2} = univ by decide,
    Spectral.Tensor.shared_all] at l
  rw [show ({none,some (1 : Fin 3)} : Finset _) ∪ {none,some 2} = {none,some 1,some 2} by
    decide] at m
  exact l.trans (Spectral.Tensor.mul_le_mul_left _ _ _ m)

theorem endpoints (h : Arms) (a : Prices.Atlas K Twig) (g : S → Option (Fin 3)) :
    a.price (tips h ∘ g) 2 ≤ h.X+h.Y+h.Z := by
  have p : Spectral.Tensor.place g (2 : Spectral.Tensor K S) ≤ 2 := by
    simpa only [Spectral.Tensor.place_one,one_add_one_eq_two] using
      Spectral.Tensor.place_add_le (K:=K) g 1 1
  have e (i) : a.price (tips h) (spoke K i) = Bridge.marks h i := by
    rw [spoke,a.wire]
    exact (Twig.origin_dist _).trans (tip_radius h i)
  rw [a.place,Function.comp_apply,add_assoc]
  apply (Price.mono a (tips h) (p.trans (spokes _))).trans
  apply (Price.mul a _ _ _).trans
  apply add_le_add (e _).le
  exact (Price.mul a _ _ _).trans (add_le_add (e _).le (e _).le)

theorem to_endpoints (h : Arms) {p : Twig} (hp : p.radius ≤ Bridge.marks h p.arm) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      dist (tips h none) p = t * dist (tips h none) (tips h (some p.arm)) ∧
      dist p (tips h (some p.arm)) = (1-t) * dist (tips h none) (tips h (some p.arm)) := by
  have d := Bridge.marks_pos h p.arm
  refine ⟨p.radius/Bridge.marks h p.arm,div_nonneg p.radius_nonneg d.le,
    (div_le_one d).mpr hp,?_⟩
  simp only [show tips h none = Twig.origin by rfl,Twig.origin_dist,tip_radius,
    div_mul_cancel₀ _ d.ne',sub_mul,one_mul,true_and]
  rw [Twig.dist_eq,ite_eq_left (by rfl),tip_radius,abs_of_nonpos (sub_nonpos.mpr hp),neg_sub]

theorem diagonal (h : Arms) (a : Prices.Atlas K Twig) (p : S → Twig)
    (hp : ∀ i, (p i).radius ≤ Bridge.marks h (p i).arm) :
    a.price p 2 ≤ h.X+h.Y+h.Z := by
  suffices ∀ U : Finset S, ∀ z : S → Twig, (∀ i ∈ U, z i = p i) →
      (∀ i ∉ U, ∃ j, z i = tips h j) → a.price z 2 ≤ h.X+h.Y+h.Z from
    this univ p (fun _ _ => rfl) (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro z _ hz
    choose g hg using fun i => hz i (notMem_empty _)
    rw [show z = tips h ∘ g from funext hg]
    exact endpoints h a g
  | @insert i U hi ih =>
    intro z h₁ h₂
    have zi := h₁ i (mem_insert_self _ _)
    let w (j : Option (Fin 3)) := Function.update z i (tips h j)
    have b (j) : a.price (w j) 2 ≤ h.X+h.Y+h.Z := by
      apply ih
      · intro k hk
        unfold w
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact h₁ k (mem_insert_of_mem hk)
      intro k hk
      by_cases eq : k = i
      · subst k
        exact ⟨j,Function.update_self ..⟩
      rw [show w j k = z k from Function.update_of_ne eq _ _]
      exact h₂ k (by simp [eq,hk])
    let j := some (z i).arm
    obtain ⟨t,ht,ut,hl,hr⟩ := to_endpoints h (p:=z i) (zi ▸ hp i)
    have along (k) :
        dist (w none k) (z k) = t*dist (w none k) (w j k) ∧
        dist (z k) (w j k) = (1-t)*dist (w none k) (w j k) := by
      by_cases eq : k=i
      · subst k
        simp only [w,Function.update_self]
        exact ⟨hl,hr⟩
      simp [w,Function.update_of_ne eq]
    apply (a.chord (x:=w none) (y:=w j) (z:=z) ht ut (fun k => (along k).1)
      (fun k => (along k).2) 2).trans
    linarith only [mul_le_mul_of_nonneg_left (b none) (sub_nonneg.mpr ut),
      mul_le_mul_of_nonneg_left (b j) ht]

end BorderRank.Net
