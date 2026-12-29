import BorderRank.SteeringIntervals

/-!
The terminal conversion of Lemma E.2. We use the rectangular subset of
held monomials with degree T+i and x exponent j, with i,j<T and 3T≤H.
This gives T² independent copies by an explicit polynomial degeneration.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Polynomial
universe u
variable {F : Type u} [Field F] {H K T g V : ℕ}

theorem weight_select {A B : Tensor F}
    (x : B.L → A.L) (y : B.M → A.M) (z : B.R → A.R)
    (a : B.L → ℕ) (b : B.M → ℕ) (c : B.R → ℕ) (m : ℕ)
    (ok : ∀ i j k, (a i + b j + c k = m ∧ A.val (x i) (y j) (z k) = B.val i j k) ∨
        (B.val i j k = 0 ∧ (A.val (x i) (y j) (z k) = 0 ∨ m < a i + b j + c k))) :
    Deg A B := by
  refine ⟨⟨fun i l => X^(a i) * pt (x i) l, fun j l => X^(b j) * pt (y j) l,
      fun k l => X^(c k) * pt (z k) l⟩,m,?_⟩
  intro i j k
  dsimp only
  rw [Tensor.scale, Tensor.at_pt, ← pow_add, ← pow_add]
  rcases ok i j k with ⟨he,hv⟩ | ⟨h0,he | hg⟩
  · rw [he,hv]; exact Agree.rfl _
  · rw [h0,he,map_zero,mul_zero]; exact Lead.zero
  · rw [h0]; exact Lead.higher hg _

abbrev Key (T : ℕ) := Fin T × Fin T
abbrev Idx (T K g : ℕ) := Key T × Fin T × Fin K × Fin g

def wirePos (h : (T*T)*g ≤ V) (i : Key T) (k : Fin g) : Fin V :=
  pack h ((Fintype.equivFinOfCardEq (by simp) : Key T ≃ Fin (T*T)) i) k

theorem wirePos_eq (h : (T*T)*g ≤ V) (i j : Key T) (k r : Fin g) :
    wirePos h i k = wirePos h j r ↔ i=j ∧ k=r := by
  simp [wirePos,pack_eq]

def leftWt (x : Key T) := x.1.val^2 + x.2.val^2
def midWt (y : Idx T K g) :=
  (y.1.1.val^2 + 2*y.1.1.val*y.2.1.val) + (y.1.2.val^2 + 2*y.1.2.val*y.2.2.1.val)
def rightWt (y : Idx T K g) :=
  (top T T - 2*y.1.1.val*(y.1.1.val+y.2.1.val)) +
    (top T K - 2*y.1.2.val*(y.1.2.val+y.2.2.1.val))

theorem wt_sum (i : Key T) (y : Fin T) (u : Fin K) (r : Fin g) :
    leftWt i + midWt (i,y,u,r) + rightWt (i,y,u,r) = top T T + top T K := by
  unfold leftWt midWt rightWt
  dsimp
  linarith only [agrees i.1 y, agrees i.2 u]

theorem wt_strict (x i : Key T) (y z : Fin T) (u v : Fin K) (r : Fin g)
    (hy : x.1.val+y.val=i.1.val+z.val)
    (hu : x.2.val+u.val=i.2.val+v.val) (h : x ≠ i) :
    top T T + top T K < leftWt x + midWt (i,y,u,r) + rightWt (i,z,v,r) := by
  unfold leftWt midWt rightWt
  dsimp
  by_cases hf : x.1=i.1
  · have hs : x.2 ≠ i.2 := fun e => h (Prod.ext hf e)
    have he : y=z := by rw [hf] at hy; exact Fin.ext (by omega)
    rw [hf,he]
    linarith only [agrees i.1 z,disagrees x.2 i.2 u v hu hs]
  · by_cases hs : x.2 = i.2
    · have he : u=v := by rw [hs] at hu; exact Fin.ext (by omega)
      rw [hs,he]
      linarith only [disagrees x.1 i.1 y z hy hf,agrees i.2 v]
    · linarith only [disagrees x.1 i.1 y z hy hf,disagrees x.2 i.2 u v hu hs]

@[reducible] def indexedWires (F : Type u) [Field F] (T K g : ℕ) : Tensor F where
  L := Key T
  M := Idx T K g
  R := Idx T K g
  val x y z := if x=y.1 ∧ y=z then 1 else 0

theorem reindex_wires (F : Type u) [Field F] (T K g : ℕ) :
    Deg (indexedWires F T K g)
      ((diag F (T*T)).prod (ThinMatmul.Border.dot F (T*(K*g)))) := by
  let f : Fin (T*T) ≃ Key T := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : Fin (T*(K*g)) ≃ Fin T × Fin K × Fin g :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine Deg.select (fun x => f x.1) (fun y => (f y.1,e y.2)) (fun z => (f z.1,e z.2)) ?_
  rintro ⟨x,_⟩ ⟨i,y⟩ ⟨j,z⟩
  simp only [Tensor.prod,diag,ThinMatmul.Border.dot,Prod.mk.injEq,
    e.apply_eq_iff_eq,f.apply_eq_iff_eq]
  split_ifs <;> simp <;> grind

def held (h : 3*T ≤ H) (x : Key T) : Band H 0 :=
  point (T+x.1.val) x.2.val (by omega) (by omega)
def input (h : 3*T ≤ H) (y : Fin T) (u : Fin K) : Band H K :=
  point y.val u.val (by omega) (by omega)
def output (h : 3*T ≤ H) (i : Key T) (z : Fin T) (v : Fin K) : Band H K :=
  point (T+i.1.val+z.val) (i.2.val+v.val) (by omega) (by omega)

/-- Terminal weighted restriction, with explicit counts for every field. -/
theorem recover_wires (F : Type u) [Field F] (K : ℕ)
    (h : 3*T ≤ H) (cap : (T*T)*g ≤ V) :
    Deg ((aux F H K).prod (ThinMatmul.Border.dot F V))
      ((diag F (T*T)).prod (ThinMatmul.Border.dot F (T*(K*g)))) := by
  apply Deg.trans _ (reindex_wires F T K g)
  refine weight_select (fun x => (held h x, ()))
    (fun y => (input h y.2.1 y.2.2.1,wirePos cap y.1 y.2.2.2))
    (fun z => (output h z.1 z.2.1 z.2.2.1,wirePos cap z.1 z.2.2.2))
    leftWt midWt rightWt (top T T + top T K) ?_
  rintro x ⟨i,y,u,r⟩ ⟨j,z,v,t⟩
  change Key T at x
  simp only [Tensor.prod,aux,ThinMatmul.Border.dot,wirePos_eq,
    held,input,output,excess,xpos,point,Prod.mk.injEq]
  by_cases matchkey : i=j ∧ r=t
  · obtain ⟨rfl,rfl⟩ := matchkey
    simp only [true_and,ite_true,mul_one]
    by_cases matchx : x=i
    · subst x
      by_cases my : y=z ∧ u=v
      · obtain ⟨rfl,rfl⟩ := my
        exact Or.inl ⟨wt_sum i y u r, by simp⟩
      · right
        simp [my]
        left; omega
    · right
      refine ⟨by simp [matchx], ?_⟩
      split_ifs
      · rename_i meet
        exact Or.inr (wt_strict x i y z u v r (by omega) meet.2 matchx)
      · rename_i hm; exact Or.inl (ite_eq_right hm)
  · right
    have h₁ : ¬(x=i ∧ i=j ∧ y=z ∧ u=v ∧ r=t) := fun e => matchkey ⟨e.2.1,e.2.2.2.2⟩
    exact ⟨by rw [ite_eq_right h₁], Or.inl (by rw [ite_eq_right matchkey,mul_zero])⟩

/-- Lemma E.2, final assertion. Constants are 1/25 and 1 respectively.
All counts refer to independent copies and one wire per copy. -/
theorem harvest (F : Type u) [Field F] (K : ℕ) (hH : 4 ≤ H) (hV : H^2 ≤ V) :
    ∃ m W : ℕ, H^2 ≤ 25*m ∧ V*K ≤ H*W ∧
      Deg ((aux F H K).prod (ThinMatmul.Border.dot F V))
          ((diag F m).prod (ThinMatmul.Border.dot F W)) := by
  let t := H/3
  let g := V/(t*t)
  have ht : 3*t ≤ H := by unfold t; omega
  have hpos : 0 < t := by unfold t; omega
  have h5 : H ≤ 5*t := by unfold t; omega
  have htt : 0 < t*t := by positivity
  have hlt : t*t ≤ V := by
    exact (Nat.mul_le_mul (by omega : t ≤ H) (by omega : t ≤ H)).trans (by simpa [sq] using hV)
  have hg : 1 ≤ g := (Nat.le_div_iff_mul_le htt).mpr (by simpa)
  refine ⟨t*t, t*(K*g), ?_, ?_, recover_wires F K ht (Nat.mul_div_le V (t*t))⟩
  · calc H^2 ≤ (5*t)^2 := Nat.pow_le_pow_left h5 _
         _ = 25*(t*t) := by ring
  · have hv : V < (g+1)*(t*t) := by
      have r := Nat.mod_lt V htt
      have hr := Nat.mod_add_div V (t*t)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g]
      unfold g; omega
    calc V*K ≤ ((g+1)*(t*t))*K := Nat.mul_le_mul_right _ hv.le
         _ ≤ ((3*g)*(t*t))*K := Nat.mul_le_mul_right _
           (Nat.mul_le_mul_right _ (by omega : g+1 ≤ 3*g))
         _ = 3*t*(t*(K*g)) := by ring
         _ ≤ H*(t*(K*g)) := Nat.mul_le_mul_right _ ht

end BorderRank.Steering
