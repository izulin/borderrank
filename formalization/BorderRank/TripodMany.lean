import BorderRank.TripodRegister
/-! Powers with an arbitrary finite index set. -/
namespace BorderRank.Tripod
noncomputable section
set_option autoImplicit false
open scoped Classical
universe u
variable {K : Type u} [Field K] {h : Arms}

@[reducible] def many (A : Tensor K) (C : Type) [Fintype C] : Tensor K where
  shape := ⟨C → A.shape.X,C → A.shape.Y,C → A.shape.Z⟩
  val x y z := ∏ c, A.val (x c) (y c) (z c)

theorem many_congr (A : Tensor K) {C D : Type} [Fintype C] [Fintype D] (e : C ≃ D) :
    many A C ⊵ many A D :=
  Deg.select (fun i => i ∘ e) (fun j => j ∘ e) (fun k => k ∘ e)
    (fun i j k => e.prod_comp fun x => A.val (i x) (j x) (k x))

theorem many_price (s : Contact K h) (A : Tensor K) (C : Type) [Fintype C] :
    s.f (many A C) = s.f A ^ Fintype.card C := by
  refine Fintype.induction_empty_option
    (P := fun C _ => s.f (many A C) = s.f A ^ Fintype.card C) ?_ ?_ ?_ C
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e,← ih]
    exact le_antisymm (s.mono (many_congr A e)) (s.mono (many_congr A e.symm))
  · rw [Fintype.card_eq_zero,pow_zero,← Nat.cast_one (R := ℝ),← s.diag]
    apply le_antisymm <;> apply s.mono
    · refine Deg.select (fun _ => 0) (fun _ => 0) (fun _ => 0) ?_
      intros; simp
    · refine Deg.select (fun _ a => a.elim) (fun _ a => a.elim) (fun _ a => a.elim) ?_
      intro i j k
      simp [Subsingleton.elim i j,Subsingleton.elim j k]
  · intro α _ ih
    rw [Fintype.card_option,pow_succ',← ih,← s.mul]
    apply le_antisymm <;> apply s.mono
    · refine Deg.select (fun i => (i none,i ∘ some)) (fun j => (j none,j ∘ some))
        (fun k => (k none,k ∘ some)) ?_
      intro i j k
      exact (Fintype.prod_option (fun c => A.val (i c) (j c) (k c))).symm
    · refine Deg.select (fun i => fun c => Option.elim c i.1 i.2) (fun j => fun c => Option.elim c j.1 j.2)
        (fun k => fun c => Option.elim c k.1 k.2) ?_
      intro i j k
      exact Fintype.prod_option (fun c => A.val (Option.elim c i.1 i.2)
        (Option.elim c j.1 j.2) (Option.elim c k.1 k.2))

end
end BorderRank.Tripod
