import BorderRank.TripodSharing

/-! Reuse of input copies for different requested target multiplicities.
The low digits of the input index choose the output copy and the high
digits choose the source slot of the restricted map. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {n R r l : ℕ} {I : Format}

def pair (e : R = r*l) : Fin R ≃ Fin r × Fin l :=
  (finCongr e).trans finProdFinEquiv.symm

theorem pair_mod (e : R = r*l) (x : Fin R) : (pair e x).2.val = x.val % l := by
  subst R
  simp only [pair,Equiv.trans_apply,finProdFinEquiv_symm_apply]
  rfl

abbrev multi (l : ℕ) (I : Format) : Format := (⟨Fin l,Fin l,Fin l⟩ : Format).prod I

def repeatMap (W : Tensor K) (e : R = r*l) (f : Maps K (batch r W).shape I) :
    Maps K (batch R W).shape (multi l I) where
  x a x := if (pair e x.1).2 = a.1 then f.x a.2 ((pair e x.1).1,x.2) else 0
  y a x := if (pair e x.1).2 = a.1 then f.y a.2 ((pair e x.1).1,x.2) else 0
  z a x := if (pair e x.1).2 = a.1 then f.z a.2 ((pair e x.1).1,x.2) else 0

theorem expand (W : Tensor K) (f : Maps K (batch R W).shape I) (i j k) :
    f.act (batch R W).val i j k = ∑ s : Fin R, ∑ a, f.x i (s,a) *
      ∑ b, f.y j (s,b) * ∑ c, f.z k (s,c) * W.val a b c := by
  simp only [Maps.act,batch,Tensor.prod,unitTensor]
  simp [ite_mul,mul_ite,ite_and]
  change (∑ x : Fin R × W.shape.X, f.x i x *
    ∑ y : Fin R × W.shape.Y, if x.1 = y.1 then f.y j y *
      ∑ z : Fin R × W.shape.Z, if y.1 = z.1 then f.z k z * W.val x.2 y.2 z.2 else 0 else 0) = _
  simp [Fintype.sum_prod_type]

theorem diagonal (W : Tensor K) (e : R = r*l) (f : Maps K (batch r W).shape I) :
    (batch R W).image (repeatMap W e f) = batch l ((batch r W).image f) := by
  apply congrArg (Tensor.mk (multi l I))
  funext i j k
  change (repeatMap W e f).act (batch R W).val i j k =
    (if i.1 = j.1 ∧ j.1 = k.1 then (1:K) else 0) * f.act (batch r W).val i.2 j.2 k.2
  rw [expand,expand,← Equiv.sum_comp (pair e).symm,Fintype.sum_prod_type]
  simp [repeatMap,ite_mul,mul_ite]
  split_ifs <;> grind

variable {l₁ l₂ l₃ r₁ r₂ r₃ : ℕ} {A B C : Format}

abbrev frame3 (l₁ l₂ l₃ : ℕ) (A B C : Format) : Format :=
  ⟨Fin l₁ × A.X,Fin l₂ × B.Y,Fin l₃ × C.Z⟩

def crossMap (W : Tensor K) (e₁ : R = r₁*l₁) (e₂ : R = r₂*l₂) (e₃ : R = r₃*l₃)
    (f : Maps K (batch r₁ W).shape A) (g : Maps K (batch r₂ W).shape B)
    (h : Maps K (batch r₃ W).shape C) :
    Maps K (batch R W).shape (frame3 l₁ l₂ l₃ A B C) :=
  ⟨(repeatMap W e₁ f).x,(repeatMap W e₂ g).y,(repeatMap W e₃ h).z⟩

theorem support (W : Tensor K) (e₁ : R = r₁*l₁) (e₂ : R = r₂*l₂) (e₃ : R = r₃*l₃)
    (f : Maps K (batch r₁ W).shape A) (g : Maps K (batch r₂ W).shape B)
    (h : Maps K (batch r₃ W).shape C) (d₁ : l ∣ l₁) (d₂ : l ∣ l₂) (d₃ : l ∣ l₃)
    (i : Fin l₁ × A.X) (j : Fin l₂ × B.Y) (k : Fin l₃ × C.Z)
    (ne : ¬ (i.1.val % l = j.1.val % l ∧ j.1.val % l = k.1.val % l)) :
    (crossMap W e₁ e₂ e₃ f g h).act (batch R W).val i j k = 0 := by
  rw [expand]
  apply sum_eq_zero
  intro s _
  by_cases p : (pair e₁ s).2 = i.1
  · by_cases q : (pair e₂ s).2 = j.1
    · have t : (pair e₃ s).2 ≠ k.1 := by
        intro t
        apply ne
        rw [← p,← q,← t,pair_mod,pair_mod,pair_mod,
          Nat.mod_mod_of_dvd _ d₁,Nat.mod_mod_of_dvd _ d₂,Nat.mod_mod_of_dvd _ d₃]
        exact ⟨rfl,rfl⟩
      simp [crossMap,repeatMap,t]
    simp [crossMap,repeatMap,q]
  simp [crossMap,repeatMap,p]

end BorderRank.Tripod.Sharing
