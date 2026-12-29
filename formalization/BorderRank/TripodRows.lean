import BorderRank.TripodMixing

/-! Subtract the whole row of off-diagonal blocks at once. The
coordinate identity is obtained by a permutation of the inputs
depending on the row and the common column name. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tripod.Moving
open Finset Real
open scoped Classical
universe u
variable {K : Type u} [Field K] {h : Arms} {B Q J D R : ℕ} {I H : Format}

def remove (T : Fin J → Fin J → Coeff K I) (a : Fin J) : Coeff K (register T).shape :=
  ∑ b, correction T a b

theorem register_rows (s : Contact K h) (T : Fin J → Fin J → Coeff K I)
    (W : Tensor K) (e : ∀ i, (⟨I,T i i⟩ : Tensor K) = W) (pj : 0 < J) :
    J*s.f W ≤ s.f (register T) + ∑ i, s.f ⟨_,remove T i⟩ := by
  let a : Fin J := ⟨0,pj⟩
  have ee (i) : T i i = T a a := by
    have E := (e i).trans (e a).symm
    cases Tensor.mk.inj E with
    | intro _ he => exact eq_of_heq he
  rw [← e a,← s.copies]
  have E : (batch J (⟨I,T a a⟩ : Tensor K)).val = (register T).val + ∑ i,remove T i := by
    funext i j k
    have sum (f : Fin J → Coeff K (register T).shape) :
        (∑ a, f a) i j k = ∑ a, f a i j k := by
      exact coeff_sum f i j k
    change _ = (register T).val i j k + (∑ a, ∑ b, correction T a b) i j k
    simp_rw [sum]
    simp only [register,unitTensor,correction]
    simp_rw [← Finset.ite_sum_zero]
    simp
    by_cases q : j.1 = k.1 <;> by_cases v : i.1 = j.1
    · simp [v,q,ee]
    · simp [← q,v]
    · simp [v,q]
    · simp [v,q,Ne.symm q]
  have a' := s.add (register T).val (∑ i,remove T i)
  rw [← E] at a'
  exact a'.trans (add_le_add le_rfl (s.sum_le _))

variable (F : Family B Q J D) (t : Formula K R I) (p : Formula K (R^B) H)

def row (a : Fin J) : Coeff K (register (blocks F t p)).shape :=
  fun i j k => ∑ b, ∑ u : Row B Q D → Fin R,
    F.left a t.x (fun v m => p.x v (number B R m)) b u i *
    F.right a t.y (fun v m => p.y v (number B R m)) b u j *
    F.right a t.z (fun v m => p.z v (number B R m)) b u k

theorem remove_eq (a : Fin J) : remove (blocks F t p) a = row F t p a := by
  funext i j k
  unfold remove row
  rw [coeff_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hi : i.1 = a
  · by_cases hj : j.1 = b
    · by_cases hk : k.1 = b
      · by_cases ne : a = b
        · simp [Family.right,correction,ne]
        simp only [correction,hi,hj,hk,ne,ne_eq,not_false_eq_true,ite_true,true_and,
          Family.left,Family.right,neg_mul,Finset.sum_neg_distrib,blocks]
        apply congrArg Neg.neg
        let e := (F.layout a b).arrowCongr (Equiv.refl (Fin R))
        refine Fintype.sum_equiv e.symm _ _ ?_
        intro u
        let x := Equiv.sumCongr (F.pick a b) (Equiv.refl (Old B Q))
        have u1 : e.symm u ∘ x.symm = u ∘ F.slot a := by
          funext c
          change u (F.slot a (x (x.symm c))) = u (F.slot a c)
          rw [Equiv.apply_symm_apply]
        have u2 : e.symm u ∘ (F.link a b).symm = u ∘ F.slot b := by
          funext c
          change u (F.layout a b ((F.layout a b).symm (F.slot b c))) = u (F.slot b c)
          rw [Equiv.apply_symm_apply]
        dsimp only [X,Y,Z]
        rw [u2]
        exact congrArg (fun r => arm t.x (fun v m => p.x v (number B R m)) i.2 r *
          arm t.y (fun v m => p.y v (number B R m)) j.2 (u ∘ F.slot b) *
          arm t.z (fun v m => p.z v (number B R m)) k.2 (u ∘ F.slot b)) u1.symm
      simp [Family.right,correction,hk]
    simp [Family.right,correction,hj]
  simp [Family.left,correction,hi]

theorem homogeneous (h : Arms) {a : ℝ} (_p : 0 < a) : G (h.X*a) (h.Y*a) (h.Z*a) = a := by
  have e : harmonic (h.X*a) (h.Y*a) (h.Z*a) = harmonic h.X h.Y h.Z * a := by
    unfold harmonic
    have d : 1/(h.X*a) + 1/(h.Y*a) + 1/(h.Z*a) = (1/h.X+1/h.Y+1/h.Z)/a := by ring
    rw [d,div_div_eq_mul_div]
    ring
  unfold G
  rw [e]
  have u := h.unit
  unfold G at u
  linear_combination a*u

theorem total_distance (h : Arms) {a : ℝ} (pa : 0 < a) (pq : 0 < Q) (dm : D ≤ B) :
    (∑ t : Row B Q D, G (h.X*distance a (joint t)) (h.Y*distance a (plain t))
      (h.Z*distance a (plain t))) =
    D * G (h.X*a) h.Y h.Z + ((B:ℝ)-D)*a + ((B:ℝ)*Q-B) := by
  have le : B ≤ B*Q := Nat.le_mul_of_pos_right _ pq
  simp only [Fintype.sum_sum_type,joint,plain,distance,Bool.false_eq_true,ite_false,
    ite_true,mul_one,h.unit,homogeneous h pa,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub dm,Nat.cast_sub le,Nat.cast_mul,Old]

end BorderRank.Tripod.Moving
