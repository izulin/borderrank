import BorderRank.TripodRoutes
import BorderRank.TripodSlots

/-! The full price and the diagonal terms of the threshold register.
This computation works with the actual number R of scalar products. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Moving
open Finset Real
open scoped Classical
universe u
variable {K : Type u} [Field K] {h : Arms} {B Q J D R : ℕ} {I H : Format}

theorem full_cost (s : Contact K h) {S : Type} [Fintype S]
    (x : Fin J → S → I.X → K) (y : Fin J → S → I.Y → K)
    (z : Fin J → S → I.Z → K) :
    s.f (register (I:=I) (fun a b i j k => ∑ u,x a u i * y b u j * z b u k)) ≤
      Fintype.card S * (J:ℝ)^(h.Y+h.Z) := by
  rw [← s.yz,← s.copies]
  apply s.mono
  let e := (Fintype.equivFin S).symm
  refine Deg.exactImage ⟨fun i t => x i.1 (e t.1) i.2,
    fun j t => if j.1 = t.2.2 then y j.1 (e t.1) j.2 else 0,
    fun k t => if k.1 = t.2.2 then z k.1 (e t.1) k.2 else 0⟩ ?_
  funext i j k
  rw [Sharing.expand]
  change _ = if j.1=k.1 then ∑ u,x i.1 u i.2 * y j.1 u j.2 * z j.1 u k.2 else 0
  by_cases ne : j.1 = k.1
  · simp [mm,Fintype.sum_prod_type,ite_mul,mul_ite,ne,mul_assoc]
    exact e.sum_comp (fun d => x i.1 d i.2 * (y k.1 d j.2 * z k.1 d k.2))
  simp [mm,Fintype.sum_prod_type,ite_mul,mul_ite,ne,Ne.symm ne]

abbrev Formula (K : Type u) [Field K] (R : ℕ) (I : Format) :=
  Maps K (unitTensor K R).shape I

def number (B R : ℕ) : (Fin B → Fin R) ≃ Fin (R^B) :=
  Fintype.equivFinOfCardEq (by simp)

abbrev outBy (M : Type) [Fintype M] (H I : Format) : Format :=
  H.prod ⟨M → I.X,M → I.Y,M → I.Z⟩

abbrev out (B Q : ℕ) (H I : Format) : Format := outBy (Old B Q) H I

variable (F : Family B Q J D) (t : Formula K R I) (p : Formula K (R^B) H)

def X (t : Formula K R I) (p : Formula K (R^B) H) :=
  arm (Q:=Q) t.x (fun v u => p.x v (number B R u))
def Y (t : Formula K R I) (p : Formula K (R^B) H) :=
  arm (Q:=Q) t.y (fun v u => p.y v (number B R u))
def Z (t : Formula K R I) (p : Formula K (R^B) H) :=
  arm (Q:=Q) t.z (fun v u => p.z v (number B R u))

def blocks (a b : Fin J) : Coeff K (out B Q H I) :=
  fun i j k => ∑ u : Grid B Q → Fin R,
    X t p i (u ∘ F.slot a) * Y t p j (u ∘ F.slot b) * Z t p k (u ∘ F.slot b)

theorem blocks_cost (s : Contact K h) :
    s.f (register (blocks F t p)) ≤ (R:ℝ)^(B*Q)*(J:ℝ)^(h.Y+h.Z) := by
  apply (full_cost s (I:=out B Q H I)
    (fun a u i => X t p i (u ∘ F.slot a))
    (fun a u j => Y t p j (u ∘ F.slot a))
    (fun a u k => Z t p k (u ∘ F.slot a))).trans
  simp [Grid]

theorem act (t : Formula K R I) (i j k) :
    t.act (unitTensor K R).val i j k = ∑ l,t.x i l * t.y j l * t.z k l := by
  simpa only [mul_assoc] using
    Maps.diagonal (A := (⟨I,0⟩ : Tensor K)) t i j k

theorem blocks_diag (a : Fin J) :
    (⟨_,blocks F t p a a⟩ : Tensor K) =
      ((unitTensor K (R^B)).image p).prod (many ((unitTensor K R).image t) (Old B Q)) := by
  apply congrArg (Tensor.mk (out B Q H I))
  funext i j k
  let e := ((F.slot a).symm.arrowCongr (Equiv.refl (Fin R))).trans
    (Equiv.sumArrowEquivProdArrow (Fin B) (Old B Q) (Fin R))
  change _ = p.act (unitTensor K (R^B)).val i.1 j.1 k.1 *
    ∏ l,t.act (unitTensor K R).val (i.2 l) (j.2 l) (k.2 l)
  rw [act,← Equiv.sum_comp (number B R)]
  simp_rw [act t]
  rw [Fintype.prod_sum,sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  intro u
  simp only [X,Y,Z,arm,prod_mul_distrib]
  dsimp only [e,Equiv.trans_apply,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow,
    Equiv.coe_fn_mk,Function.comp_apply,Equiv.refl_apply,Equiv.symm_symm]
  ring!

end BorderRank.Tripod.Moving
