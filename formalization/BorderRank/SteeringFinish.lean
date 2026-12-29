import BorderRank.SteeringBudget

/-!
Convert all three auxiliary factors back to independent matrix products.
Polynomial evaluation supplies a further diagonal factor whose length
is at least the shorter input length.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {A B C D : Tensor F} {a w : Sizes}
    {m n r t J V H K : ℕ}

@[reducible] def matrix (F : Type u) [Field F] (a b c : ℕ) : Tensor F where
  L := Fin a × Fin b
  M := Fin b × Fin c
  R := Fin a × Fin c
  val i j k := if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0

theorem matrix_of_deck (F : Type u) [Field F] (m n r : ℕ) :
    Deg (deck (ThinMatmul.Border.dot F r) (ThinMatmul.Border.dot F m) (ThinMatmul.Border.dot F n))
      (matrix F m n r) := by
  refine Deg.select (fun i => ((),i.1,i.2)) (fun j => (j.2,(),j.1)) (fun k => (k.2,k.1,())) ?_
  rintro ⟨i,j⟩ ⟨x,y⟩ ⟨u,v⟩
  simp only [deck,Tensor.prod,Tensor.cycle,ThinMatmul.Border.dot]
  split_ifs <;> simp <;> grind

theorem diag_join (F : Type u) [Field F] (m n : ℕ) :
    Deg ((diag F m).prod (diag F n)) (diag F (m*n)) := by
  let e := divmod m n
  refine Deg.select e e e ?_
  intro x y z
  have h (a b : Fin (m*n)) : a=b ↔ (e a).1 = (e b).1 ∧ (e a).2 = (e b).2 := by
    rw [← Prod.ext_iff,e.apply_eq_iff_eq]
  simp only [Tensor.prod,diag,h]
  split_ifs <;> simp <;> grind

theorem fuse (A : Tensor F) (m n : ℕ) : Deg (copies m (copies n A)) (copies (m*n) A) :=
  (Deg.unassoc ..).trans ((diag_join ..).keep _)

theorem merge_copies (A B : Tensor F) (m n : ℕ) :
    Deg ((copies m A).prod (copies n B)) (copies (m*n) (A.prod B)) := by
  apply (Deg.assoc ..).trans
  apply (independently _ (Deg.unassoc ..)).trans
  apply (independently _ ((Deg.swap ..).keep _)).trans
  apply (independently _ (Deg.assoc ..)).trans
  exact fuse _ _ _

theorem harvest_card (F : Type u) [Field F] (K : ℕ) (h : 4 ≤ H) (hw : H^2 ≤ V) :
    ∃ m W : ℕ, H^2 ≤ 25*m ∧ V*K ≤ H*W ∧
      Deg (card F H K V) (copies m (ThinMatmul.Border.dot F W)) := by
  obtain ⟨m,W,c,w,d⟩ := harvest F K h hw
  exact ⟨m,W,c,w,(Deg.swap ..).trans d⟩

theorem harvest_cycle (h : Deg A (copies m B)) :
    Deg A.cycle (copies m B.cycle) :=
  h.cycle.trans ((diag_unrot F m).keep B.cycle)

theorem harvest_deck (F : Type u) [Field F] (K : ℕ) (h : 4 ≤ H) (hw : ∀ i, H^2 ≤ w i) :
    ∃ (m : ℕ) (u : Sizes), H^6 ≤ 25^3*m ∧ (∀ i, w i*K ≤ H*u i) ∧
      Deg (deck (card F H K (w 0)) (card F H K (w 1)) (card F H K (w 2)))
        (copies m (matrix F (u 1) (u 2) (u 0))) := by
  obtain ⟨m,x,c₀,w₀,d₀⟩ := harvest_card F K h (hw 0)
  obtain ⟨n,y,c₁,w₁,d₁⟩ := harvest_card F K h (hw 1)
  obtain ⟨r,z,c₂,w₂,d₂⟩ := harvest_card F K h (hw 2)
  let u : Sizes := fun i => if i=0 then x else if i=1 then y else z
  refine ⟨m*(n*r),u,?_,?_,?_⟩
  · rw [show H^6=H^2*(H^2*H^2) by ring]
    exact (Nat.mul_le_mul c₀ (Nat.mul_le_mul c₁ c₂)).trans (le_of_eq (by ring))
  · intro i; fin_cases i
    · exact w₀
    · exact w₁
    · exact w₂
  · have a := harvest_cycle (harvest_cycle d₁)
    have b := harvest_cycle d₂
    apply (d₀.prod ((a.prod b).trans (merge_copies ..))).trans
    apply (merge_copies ..).trans
    exact independently _ (matrix_of_deck F y z x)

theorem poly_supply (F : Type u) [Field F] (o : Fin 3) (h : ∀ i, i ≠ o → t ≤ a i) :
    Deg (poly F a o) (diag F t) := by
  have rot {A : Tensor F} (g : Deg A (diag F t)) : Deg A.cycle (diag F t) :=
    g.cycle.trans (diag_unrot ..)
  fin_cases o
  · exact rot (rot (scalar_supply F (h 1 (by decide)) (h 2 (by decide))))
  · exact rot (scalar_supply F (h 2 (by decide)) (h 0 (by decide)))
  · exact scalar_supply F (h 0 (by decide)) (h 1 (by decide))

theorem finish (F : Type u) [Field F] (o : Fin 3) (K : ℕ)
    (h : 4 ≤ H) (hw : ∀ i, H^2 ≤ w i) (ha : ∀ i, i ≠ o → t ≤ a i) :
    ∃ (m : ℕ) (u : Sizes), H^6 ≤ 25^3*m ∧ (∀ i, w i*K ≤ H*u i) ∧
      Deg (station F a w o H K)
        (copies m (copies t (matrix F (u 1) (u 2) (u 0)))) := by
  obtain ⟨m,u,hm,hu,d⟩ := harvest_deck F K h hw
  refine ⟨m,u,hm,hu,?_⟩
  apply ((poly_supply F o ha).prod d).trans
  apply (Deg.unassoc ..).trans
  exact ((Deg.swap ..).keep _).trans (Deg.assoc ..)

end BorderRank.Steering
