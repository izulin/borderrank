import BorderRank.SteeringStock

/-!
Pooling using the continuation value. Give each live state the value
of its discounted survival probability divided by the current population
normalizer. The total value drops by at most one rounding error per
distinct state per layer, regardless of the number of incoming histories.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Stock
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {α β : Type} {T : α → Tensor F} {U : β → Tensor F}
    {X : Tensor F} {f : α → ℝ} {g : β → ℝ} {d e c : ℝ}

def credit (f : α → ℝ) (xs : List α) := (xs.map f).sum

theorem plus (f : α → ℝ) (l r : List α) :
    credit f (l++r) = credit f l+credit f r := by simp [credit]

theorem same (f : α → ℝ) (x : α) (m : ℕ) :
    credit f (List.replicate m x) = m*f x := by simp [credit,List.sum_replicate]

theorem active {xs : List α} (h : 0 < credit f xs) : ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp [credit] at h
  | cons x xs ih =>
    by_cases hx : 0 < f x
    · exact ⟨x,List.mem_cons_self,hx⟩
    have hu : 0 < credit f xs := by
      have he : credit f (x::xs)=f x+credit f xs := rfl
      linarith
    obtain ⟨y,hy,hf⟩ := ih hu
    exact ⟨y,List.mem_cons_of_mem _ hy,hf⟩

/-- A local conversion is charged once for all copies of a fixed state. -/
def convert (A : Tensor F) (U : β → Tensor F) (x : ℝ) (g : β → ℝ) (e : ℝ) : Prop :=
  ∀ m : ℕ, ∃ ys : List β, (m:ℝ)*x ≤ credit g ys + e ∧
    Deg (copies m A) (stock U ys)

/-- Operate simultaneously on all live states. The list of histories can
contain repetitions. Only the length of the state cover enters the loss. -/
theorem pool (states : List α)
    (work : ∀ x, 0 < f x → convert (T x) U (f x) g e)
    (he : 0 ≤ e) (xs : List α)
    (inside : ∀ x ∈ xs, 0 < f x → x ∈ states) :
    ∃ ys : List β, credit f xs ≤ credit g ys + states.length*e ∧
      Deg (stock T xs) (stock U ys) := by
  classical
  induction states generalizing xs with
  | nil =>
    refine ⟨[],?_,discard _⟩
    have hh : ¬0 < credit f xs := by
      intro h
      obtain ⟨x,hx,hv⟩ := active h
      exact List.not_mem_nil (inside x hx hv)
    simpa [credit] using le_of_not_gt hh
  | cons x states ih =>
    by_cases hx : 0 < f x
    · let s := xs.filter (fun y => decide (y=x))
      let rest := xs.filter (fun y => !decide (y=x))
      have hperm : (s++rest).Perm xs := List.filter_append_perm _ _
      have hrep : s = List.replicate s.length x := by
        apply List.eq_replicate_of_mem
        intro y hy
        exact of_decide_eq_true (List.mem_filter.mp hy).2
      rw [hrep] at hperm
      have inv (y) (hy : y ∈ rest) (hf : 0 < f y) : y ∈ states := by
        have h := List.mem_filter.mp hy
        exact (List.mem_cons.mp (inside y h.1 hf)).resolve_left (by simpa using h.2)
      obtain ⟨ys,hy,dy⟩ := ih rest inv
      obtain ⟨zs,hz,dz⟩ := work x hx s.length
      refine ⟨zs++ys,?_,?_⟩
      · have hh : credit f (List.replicate s.length x ++ rest) = credit f xs :=
          (hperm.map f).sum_eq
        rw [plus,same] at hh
        rw [plus,List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith
      · apply (perm hperm.symm).trans
        apply (append ..).trans
        exact (((gather ..).trans dz).sum dy).trans (join ..)
    · have inv (y) (hy : y ∈ xs) (hf : 0 < f y) : y ∈ states :=
        (List.mem_cons.mp (inside y hy hf)).resolve_left (fun h => hx (h ▸ hf))
      obtain ⟨ys,hy,dy⟩ := ih xs inv
      refine ⟨ys,?_,dy⟩
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

/-- A continuation from all stocks above a threshold to a prescribed set
of acceptable final tensors. This form permits the exit state to vary. -/
def pays (T : α → Tensor F) (f : α → ℝ) (d : ℝ) (ok : Tensor F → Prop) :=
  ∀ xs, d < credit f xs → ∃ X, ok X ∧ Deg (stock T xs) X

variable {ok : Tensor F → Prop}

theorem terminal (h : ∀ x, 0 < f x → ok (T x)) : pays T f 0 ok := by
  intro xs hs
  obtain ⟨x,hx,hf⟩ := active hs
  exact ⟨T x,h x hf,use_one hx⟩

theorem backward (h : pays U g d ok)
    (states : List α) (inside : ∀ x, 0 < f x → x ∈ states)
    (work : ∀ x, 0 < f x → convert (T x) U (f x) g e)
    (he : 0 ≤ e) (hc : d + states.length*e ≤ c) : pays T f c ok := by
  intro xs hs
  obtain ⟨ys,hy,dy⟩ := pool states work he xs (fun x _ => inside x)
  obtain ⟨X,hX,hD⟩ := h ys (by linarith)
  exact ⟨X,hX,dy.trans hD⟩

theorem start (h : pays T f d ok) (x : α) (J : ℕ) (cost : d < J*f x) :
    ∃ X, ok X ∧ Deg (copies J (T x)) X := by
  obtain ⟨X,hX,hD⟩ := h (List.replicate J x) (by rw [same];exact cost)
  exact ⟨X,hX,(spread ..).trans hD⟩

theorem binary (A : Tensor F) (x y : β)
    (work : ∀ m : ℕ, ∃ j l : ℕ, (m:ℝ)*c ≤ j*g x+l*g y+e ∧
      Deg (copies m A) ((copies j (U x)).sum (copies l (U y)))) :
    convert A U c g e := by
  intro m
  obtain ⟨j,l,h,hD⟩ := work m
  refine ⟨List.replicate j x ++ List.replicate l y,?_,?_⟩
  · rw [plus,same,same]; exact h
  · exact hD.trans (((spread ..).sum (spread ..)).trans (join ..))

theorem unary (A : Tensor F) (x : β)
    (work : ∀ m : ℕ, ∃ j : ℕ, (m:ℝ)*c ≤ j*g x+e ∧ Deg (copies m A) (copies j (U x))) :
    convert A U c g e := by
  intro m
  obtain ⟨j,h,hD⟩ := work m
  exact ⟨List.replicate j x,by rw [same];exact h,hD.trans (spread ..)⟩

end BorderRank.Steering.Stock
