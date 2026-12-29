import BorderRank.SteeringLeaf

/-!
Run a binary polynomial split while retaining a fixed orientation
of both auxiliary readers. Reversing the main readers reverses the
assignment to the two slope intervals.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Farey
universe u

variable {H K p a b c r W d e : ℕ} {F : Type u} [Field F] {S : Type} [Fintype S]

def piece (F : Type u) [Field F] (sw : Bool) (a b V K : ℕ) (g : S → Band H 0) :=
  (turn sw (ThinMatmul.Border.plain F a b)).prod (wired V (sector F K g))

theorem issue (F : Type u) [Field F] (sw : Bool) (a b W K : ℕ)
    (g : S → Band H 0) {p m : ℕ} (cap : p*m ≤ W) :
    Deg (piece F sw a b W K g)
      (((turn sw (root F p a b)).prod (sector F K g)).prod (ThinMatmul.Border.dot F m)) := by
  cases sw
  all_goals
    refine Deg.select (fun i => (i.1.1,(),i.1.2))
      (fun j => (j.1.1.2,pack cap j.1.1.1 j.2,j.1.2))
      (fun k => (k.1.1.2,pack cap k.1.1.1 k.2,k.1.2)) ?_
    rintro ⟨⟨i,x⟩,_⟩ ⟨⟨⟨u,j⟩,y⟩,s⟩ ⟨⟨⟨v,k⟩,z⟩,t⟩
    simp only [piece,wired,turn,Tensor.prod,Tensor.mirror,root,ThinMatmul.Border.plain,
      ThinMatmul.Border.dot,pack_eq]
    split_ifs <;> simp <;> grind

theorem restore_piece (F : Type u) [Field F] (sw : Bool) (a b p m K : ℕ)
    (g : S → Band H 0) :
    Deg (((turn sw (root F p a b)).prod (sector F K g)).prod (ThinMatmul.Border.dot F m))
      (piece F sw a b (p*m) K g) := by
  cases sw
  all_goals
    refine Deg.select (fun i => ((i.1,i.2.2),()))
      (fun j => ((((divmod p m j.2.1).1,j.1),j.2.2),(divmod p m j.2.1).2))
      (fun k => ((((divmod p m k.2.1).1,k.1),k.2.2),(divmod p m k.2.1).2)) ?_
    rintro ⟨i,_,x⟩ ⟨j,s,y⟩ ⟨k,t,z⟩
    have eq : s=t ↔ (divmod p m s).1 = (divmod p m t).1 ∧
        (divmod p m s).2 = (divmod p m t).2 := by
      rw [← Prod.ext_iff,(divmod p m).apply_eq_iff_eq]
    simp only [piece,wired,turn,Tensor.prod,Tensor.mirror,root,ThinMatmul.Border.plain,
      ThinMatmul.Border.dot,eq]
    split_ifs <;> simp <;> grind

def block (F : Type u) [Field F] (sw : Bool) (a b V H K : ℕ) :=
  piece F sw a b V K (id : Band H 0 → Band H 0)

theorem raw (F : Type u) [Field F] (size : (p+1)*r = b+c+a)
    (W H K d e : ℕ) :
    Deg (block F false a (b+r) W H K)
      ((piece F false a b ((p+2)*(W/(p+1))) K (low d e (id : Band H 0 → Band H 0))).sum
       (piece F true a c (W/(p+1)) K (high d e (id : Band H 0 → Band H 0)))) := by
  apply (issue F false a (b+r) W K _ (Nat.mul_div_le W (p+1))).trans
  have h := slope_split (binary F size) (id : Band H 0 → Band H 0)
    (fun i : Lo d e id => i.val) (fun i : Hi d e id => i.val)
    (a:=d) (b:=e) (fun i => i.property) (fun i => i.property) K
  apply (h.branch _).trans
  have h' := restore_piece F true a c 1 (W/(p+1)) K (high d e (id : Band H 0 → Band H 0))
  rw [Nat.one_mul] at h'
  exact (restore_piece F false a b _ _ K (low d e (id : Band H 0 → Band H 0))).sum h'

theorem raw_rev (F : Type u) [Field F] (size : (p+1)*r = b+c+a)
    (W H K d e : ℕ) :
    Deg (block F true a (b+r) W H K)
      ((piece F false a c (W/(p+1)) K (low d e (id : Band H 0 → Band H 0))).sum
       (piece F true a b ((p+2)*(W/(p+1))) K (high d e (id : Band H 0 → Band H 0)))) := by
  apply (issue F true a (b+r) W K _ (Nat.mul_div_le W (p+1))).trans
  have h := slope_split (binary F size).reverse (id : Band H 0 → Band H 0)
    (fun i : Lo d e id => i.val) (fun i : Hi d e id => i.val)
    (a:=d) (b:=e) (fun i => i.property) (fun i => i.property) K
  apply (h.branch _).trans
  have h' := restore_piece F false a c 1 (W/(p+1)) K (low d e (id : Band H 0 → Band H 0))
  rw [Nat.one_mul] at h'
  exact h'.sum (restore_piece F true a b _ _ K (high d e (id : Band H 0 → Band H 0)))

end BorderRank.Steering
