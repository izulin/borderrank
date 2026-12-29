import BorderRank.TrackingLocalized

/-! Group the terminal stocks of a finite-state splitting process
into independent products of the same size. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Finset Tripod.Sharing Steering
open scoped Classical
universe u
abbrev Raw (F : Type u) [Field F] := ThinMatmul.Border.Tensor F

variable {F : Type u} [Field F] {n : ℕ}

/-- Terminal values can be multiplied by arbitrary prices before pooling. -/
def returns (T : Fin n → Tensor F) (p : Fin n → ℝ) (A : Tensor F) (v : ℝ) :=
  ∃ m : Fin n → ℕ, A ⊵ direct (fun i => batch (m i) (T i)) ∧ v ≤ ∑ i, m i * p i

theorem none (T : Fin n → Tensor F) (p : Fin n → ℝ) (A : Tensor F)
    {v : ℝ} (hv : v ≤ 0) : returns T p A v := by
  refine ⟨fun _ => 0,?_,by simpa⟩
  exact Deg.select (fun x => Fin.elim0 x.2.1) (fun x => Fin.elim0 x.2.1)
    (fun x => Fin.elim0 x.2.1) (fun x => Fin.elim0 x.2.1)

theorem direct_cons (T : Fin (n+1) → Tensor F) :
    (T 0).sum (direct fun i : Fin n => T i.succ) ⊵ direct T := by
  let f {A : Fin (n+1) → Type} : (Σ i,A i) → A 0 ⊕ (Σ i : Fin n,A i.succ) :=
    fun x => Fin.cases (motive := fun i => A i → _)
      Sum.inl (fun i a => Sum.inr ⟨i,a⟩) x.1 x.2
  refine Deg.select (f (A:=fun i => (T i).shape.X)) (f (A:=fun i => (T i).shape.Y))
    (f (A:=fun i => (T i).shape.Z)) ?_
  have neq (i : Fin n) : (0:Fin (n+1)) ≠ i.succ := i.succ_ne_zero.symm
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
  induction i using Fin.cases <;> induction j using Fin.cases <;> induction k using Fin.cases <;>
    simp [direct,f,Tensor.sum,neq]
  rename_i i j k
  by_cases ij : j = i
  · subst j
    by_cases ik : k = i
    · subst k;simp
    simp [ik]
  simp [ij]

theorem swap_middle (A B C D : Tensor F) :
    (A.sum B).sum (C.sum D) ⊵ (A.sum C).sum (B.sum D) := by
  let f {X Y Z W : Type} : (X ⊕ Z) ⊕ Y ⊕ W → (X ⊕ Y) ⊕ Z ⊕ W
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr z) => .inr (.inl z)
    | .inr (.inl y) => .inl (.inr y)
    | .inr (.inr w) => .inr (.inr w)
  refine Deg.select f f f ?_
  rintro ((x|x)|(x|x)) ((y|y)|(y|y)) ((z|z)|(z|z)) <;> rfl

theorem direct_join (T : Fin n → Tensor F) (a b : Fin n → ℕ) :
    (direct fun i => batch (a i) (T i)).sum (direct fun i => batch (b i) (T i)) ⊵
      direct (fun i => batch (a i + b i) (T i)) := by
  induction n with
  | zero =>
    exact Deg.select (fun x => Fin.elim0 x.1) (fun x => Fin.elim0 x.1)
      (fun x => Fin.elim0 x.1) (fun x => Fin.elim0 x.1)
  | succ n ih =>
    apply (sum_pair (direct_first _) (direct_first _)).trans
    apply (swap_middle _ _ _ _).trans
    apply (sum_pair (collect_sum _ _ _) (ih (fun i => T i.succ)
      (fun i => a i.succ) (fun i => b i.succ))).trans
    exact direct_cons _

theorem returns.plus {T : Fin n → Tensor F} {p : Fin n → ℝ} {A B : Tensor F} {v w : ℝ}
    (h : returns T p A v) (k : returns T p B w) : returns T p (A.sum B) (v+w) := by
  obtain ⟨a,da,va⟩ := h
  obtain ⟨b,db,vb⟩ := k
  exact ⟨fun i => a i+b i,(sum_pair da db).trans (direct_join T a b),
    by simpa [Nat.cast_add,add_mul,sum_add_distrib] using add_le_add va vb⟩

theorem returns.one (T : Fin n → Tensor F) (p : Fin n → ℝ) (i : Fin n)
    (m : ℕ) : returns T p (batch m (T i)) (m*p i) := by
  let l := fun j => if j=i then m else 0
  have same (j : Fin n) (x : Fin (l j)) : j=i := by
    by_contra ne
    simpa [l,ne] using x.isLt
  let f {A : Fin n → Type} : (Σ j,Fin (l j) × A j) → Fin m × A i :=
    fun x => (Fin.cast (by rw [same _ x.2.1];simp [l]) x.2.1, (same _ x.2.1) ▸ x.2.2)
  refine ⟨l,?_,by simp [l]⟩
  refine Deg.select (f (A:=fun i => (T i).shape.X)) (f (A:=fun i => (T i).shape.Y))
    (f (A:=fun i => (T i).shape.Z)) ?_
  rintro ⟨j,a,x⟩ ⟨k,b,y⟩ ⟨u,c,z⟩
  have := same j a
  have := same k b
  have := same u c
  subst j k u
  simp [f,direct,unitTensor]

end BorderRank.Tracking
