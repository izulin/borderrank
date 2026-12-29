import BorderRank.SteeringIntervals
import BorderBlock

/-!
Appendix E, the slope test. An auxiliary factor carries the held variable to
both readers. This file separates a triangular split using a rational slope
and gives a recursive form for subdividing the reader wire.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Polynomial
universe u
variable {F : Type u} [Field F] {H K a b : ℕ} {A B D : Tensor F}
variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]

/-- Restrict the held monomials to a family f. -/
@[reducible] def sector (F : Type u) [Field F] (K : ℕ) (f : S → Band H 0) : Tensor F where
  L := S
  M := Band H K
  R := Band H K
  val i y z := (aux F H K).val (f i) y z

def level (a b : ℕ) (w : Band H K) : ℕ :=
  b*xpos w + a*(H-excess w)

def reverseLevel (a b : ℕ) (w : Band H K) : ℕ :=
  b*(K+H-xpos w) + a*excess w

theorem levels_match (a b : ℕ) (w : Band H 0) (y z : Band H K)
    (he : excess w + excess y = excess z) (hp : xpos w + xpos y = xpos z) :
    level a b w + level a b y + reverseLevel a b z = 2*(a*H) + b*(K+H) := by
  have hw := excess_lt w
  have hy := excess_lt y
  have hz := excess_lt z
  have ih := xpos_le z
  unfold level reverseLevel
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  have hx := Nat.mul_le_mul_left a hw.le
  have hx' := Nat.mul_le_mul_left a hy.le
  have hv := Nat.mul_le_mul_left b (show xpos z ≤ K+H by omega)
  have hd := congrArg (a * ·) he
  have hm := congrArg (b * ·) hp
  simp only [Nat.mul_add] at hd hm
  omega

theorem low_level (p : Band H 0) (h : b*xpos p < a*excess p) :
    level a b p < a*H := by
  have := Nat.mul_le_mul_left a (excess_lt p).le
  unfold level; rw [Nat.mul_sub]; omega

theorem high_level (p : Band H 0) (h : a*excess p < b*xpos p) :
    a*H < level a b p := by
  have := Nat.mul_le_mul_left a (excess_lt p).le
  unfold level; rw [Nat.mul_sub]; omega

theorem sector_form (f : S → Band H 0) (a b c : ℕ) (x : S)
    (y z : Band H K) (g : A.L → F[X]) (h : A.M → F[X]) (k : A.R → F[X]) :
    (A.prod (sector F K f)).form (row g x a) (row h y b) (row k z c) =
      if excess (f x) + excess y = excess z ∧ xpos (f x) + xpos y = xpos z
      then X^(a+b+c) * A.form g h k else 0 := by
  refine ((A.prod (sector F K f)).scale (X^a) (X^b) (X^c)
    (pair g (pt x)) (pair h (pt y)) (pair k (pt z))).trans ?_
  rw [Tensor.prod_form, Tensor.at_pt,pow_add,pow_add]
  dsimp only
  split_ifs <;> simp

def targetWeight (a b H K : ℕ) := 3*(a*H)+b*(K+H)+1

/-- The penalty aH+1 kills the remaining strict triangular block before
testing whether the held variable agrees on its side of the sector. -/
def slopeMaps (tri : Tri A B D) (f : S → Band H 0) (l : I → S) (r : J → S)
    (a b K : ℕ) :
    Maps (A.prod (sector F K f))
      ((B.prod (sector F K (f ∘ l))).sum (D.prod (sector F K (f ∘ r)))) where
  x
    | .inl x => row (tri.low.x x.1) (l x.2) (a*H)
    | .inr x => row (tri.high.x x.1) (r x.2) (level a b (f (r x.2)))
  y
    | .inl y => row (tri.low.y y.1) y.2 0
    | .inr y => row (tri.high.y y.1) y.2 (level a b y.2 + a*H + 1)
  z
    | .inl z => row (tri.low.z z.1) z.2 (2*(a*H)+b*(K+H)+1)
    | .inr z => row (tri.high.z z.1) z.2 (reverseLevel a b z.2)

set_option maxHeartbeats 700000 in
theorem slope_valid (tri : Tri A B D) (f : S → Band H 0) (l : I → S) (r : J → S)
    (low : ∀ i, b*xpos (f (l i)) < a*excess (f (l i)))
    (high : ∀ i, a*excess (f (r i)) < b*xpos (f (r i))) (K : ℕ) :
    (slopeMaps tri f l r a b K).valid (targetWeight a b H K) := by
  rintro (⟨x,i⟩|⟨x,i⟩) (⟨y,j⟩|⟨y,j⟩) (⟨z,k⟩|⟨z,k⟩)
  all_goals
    dsimp only [slopeMaps]
    erw [sector_form]
    dsimp only [Tensor.sum, Tensor.prod,sector,aux,Function.comp_apply,targetWeight]
  · rw [tri.left]
    split
    · rw [mul_one,show a*H+0+(2*(a*H)+b*(K+H)+1)=3*(a*H)+b*(K+H)+1 by omega]
      exact Agree.rfl _
    · rw [mul_zero]; exact Lead.zero
  · rw [tri.zero,mul_zero,ite_self]
    exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · split
    · rename_i h
      have := levels_match a b (f (l i)) j k h.1 h.2
      have := low_level _ (low i)
      exact Lead.higher (by omega) _
    · exact Lead.zero
  · split
    · have := high_level _ (high i)
      exact Lead.higher (by omega) _
    · exact Lead.zero
  · rw [tri.zero,mul_zero,ite_self]
    exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · rw [tri.right]
    split
    · rename_i h
      have := levels_match a b (f (r i)) j k h.1 h.2
      have hw : level a b (f (r i)) + (level a b j+a*H+1) + reverseLevel a b k =
          3*(a*H)+b*(K+H)+1 := by omega
      rw [hw, mul_one]
      exact Agree.rfl _
    · rw [mul_zero]; exact Lead.zero

/-- Two independent outputs for every triangular split and every pair of
strictly separated families of held monomials. No bound on the other maps
is imposed, so a mirrored split works too. -/
theorem slope_split (tri : Tri A B D) (f : S → Band H 0) (l : I → S) (r : J → S)
    (low : ∀ i, b*xpos (f (l i)) < a*excess (f (l i)))
    (high : ∀ i, a*excess (f (r i)) < b*xpos (f (r i))) (K : ℕ) :
    Deg (A.prod (sector F K f))
      ((B.prod (sector F K (f ∘ l))).sum (D.prod (sector F K (f ∘ r)))) :=
  ⟨_,_,slope_valid tri f l r low high K⟩

theorem separate_binary (F : Type u) [Field F] {p w m n t : ℕ}
    (size : (p+1)*t=m+n+w) (l : I → Band H 0) (r : J → Band H 0)
    (low : ∀ i, b*xpos (l i) < a*excess (l i))
    (high : ∀ i, a*excess (r i) < b*xpos (r i)) (K : ℕ) :
    Deg ((root F (p+1) w (m+t)).prod (aux F H K))
      (((root F (p+2) w m).prod (sector F K l)).sum
       ((root F 1 w n).mirror.prod (sector F K r))) :=
  slope_split (binary F size) id l r low high K

def wireTriangle (F : Type u) [Field F] (m n : ℕ) :
    Tri (ThinMatmul.Border.dot F (m+n)) (ThinMatmul.Border.dot F m)
      (ThinMatmul.Border.dot F n) where
  low := ⟨pt, fun i => pt (Fin.castAdd n i), fun i => pt (Fin.castAdd n i)⟩
  high := ⟨pt, fun i => pt (Fin.natAdd m i), fun i => pt (Fin.natAdd m i)⟩
  left := by
    intro x y z
    dsimp only
    rw [Tensor.at_pt]
    simp
  right := by
    intro x y z
    dsimp only
    rw [Tensor.at_pt]
    simp
  zero := by
    intro h y z
    change Fin m at y
    change Fin n at z
    have hne : Fin.castAdd n y ≠ Fin.natAdd m z := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [Tensor.form,pt,ThinMatmul.Border.dot,mul_ite,hne]

theorem refine_sectors (F : Type u) [Field F] (f : S → Band H 0) (l : I → S) (r : J → S)
    (low : ∀ i, b*xpos (f (l i)) < a*excess (f (l i)))
    (high : ∀ i, a*excess (f (r i)) < b*xpos (f (r i))) (K m n : ℕ) :
    Deg ((ThinMatmul.Border.dot F (m+n)).prod (sector F K f))
      (((ThinMatmul.Border.dot F m).prod (sector F K (f ∘ l))).sum
       ((ThinMatmul.Border.dot F n).prod (sector F K (f ∘ r)))) :=
  slope_split (wireTriangle F m n) f l r low high K

end BorderRank.Steering
