import BorderRank.SteeringInflate
import BorderRank.SteeringIntervals

/-!
Lemma E.3. At local polynomial order i the new auxiliary excess t
corresponds to old excess t + k + ki - u, where u is the exponent to
be inflated. The output uses 2k instead. This reindexing incorporates
the two monomial-ideal cuts directly in the maps.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

open ThinMatmul.Border Polynomial
universe u

namespace Lengthen
variable {H K k m n N : ℕ} {F : Type u} [Field F]

abbrev Arg (N H K : ℕ) := Fin N × Band H K

def valid (H n k d : ℕ) {G : ℕ} (x : Arg N G K) (i : ℕ) : Prop :=
  i < n ∧ x.1.val ≤ k*i+d+excess x.2 ∧
  k*i+d+excess x.2 < x.1.val+H ∧
  xpos x.2 + x.1.val ≤ K+(k*i+d+excess x.2)

instance (H n k d : ℕ) {G : ℕ} (x : Arg N G K) (i : ℕ) :
    Decidable (valid H n k d x i) := by unfold valid; infer_instance

def entry {d G : ℕ} (x : Arg N G K) (i : ℕ) (h : valid H n k d x i) :
    Arg n H K :=
  (⟨i,h.1⟩,point (k*i+d+excess x.2 - x.1.val) (xpos x.2) (by unfold valid at h; omega)
    (by unfold valid at h; omega))

def select (F : Type u) [Field F] (H n k d : ℕ) {G : ℕ} (x : Arg N G K) (i : ℕ) :
    Arg n H K → F[X] :=
  if h : valid H n k d x i then pt (entry x i h) else fun _ => 0

theorem lower (hk : 0 < k) {G : ℕ} (x : Arg N G K) {i : ℕ} (hx : x.1.val / k ≤ i) :
    x.1.val < k*i+k := by
  have h := Nat.lt_mul_div_succ x.1.val hk
  rw [Nat.mul_add,Nat.mul_one] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left k hx) k)

theorem input_ok (hk : 0 < k) {G U : ℕ} (x : Arg N G K) (hx : x.1.val ≤ U+k)
    (hn : U+K+H ≤ k*n) {i : ℕ} (h : x.1.val / k ≤ i)
    (ht : k*i+k+excess x.2 < x.1.val+H) : valid H n k k x i := by
  have := lower hk x h
  have := xpos_le x.2
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=k) (by omega), by omega, ht, by omega⟩

variable {A B : ℕ}

abbrev left (A H k : ℕ) := Arg (A+k+1) (H-2*k) 0
abbrev right (B H K k : ℕ) := Arg (B+k+1) (H-2*k) K
abbrev output (A B H K k : ℕ) := Arg (A+k+1 + (B+k+1)-1) (H-2*k) K

def matchTag (x : left A H k) (y : right B H K k) (z : output A B H K k) : Prop :=
    xpos x.2+xpos y.2=xpos z.2 ∧
    excess x.2+excess y.2+z.1.val = excess z.2+x.1.val+y.1.val

instance (x : left A H k) (y : right B H K k) (z : output A B H K k) :
    Decidable (matchTag x y z) := by unfold matchTag; infer_instance

theorem valid_terms (hk : 0 < k) (ha : A+H ≤ k*m) (hb : B+K+H ≤ k*n)
    (x : left A H k) (y : right B H K k) (z : output A B H K k)
    {i j l : ℕ} (h1 : x.1.val/k ≤ i) (h2 : y.1.val/k ≤ j) (h3 : l ≤ z.1.val/k)
    (he : i+j=l) (hm : matchTag x y z) :
    valid H m k k x i ∧ valid H n k k y j ∧ valid H (m+n-1) k (2*k) z l := by
  have hki : k*i+k+excess x.2 + (k*j+k+excess y.2) + z.1.val =
      k*l+2*k+excess z.2+x.1.val+y.1.val := by
    have h := hm.2
    rw [← he,Nat.mul_add]; omega
  have hz : k*l ≤ z.1.val := (Nat.mul_le_mul_left _ h3).trans (Nat.mul_div_le _ _)
  have hx := lower hk x h1
  have hy := lower hk y h2
  have := excess_lt z.2
  have hL := input_ok (H:=H) (n:=m) (U:=A) hk x (by omega) (by omega) h1 (by omega)
  have hR := input_ok (H:=H) (n:=n) (U:=B) hk y (by omega) hb h2 (by omega)
  have hle := hL.1
  have hre := hR.1
  have := xpos_le x.2
  have := xpos_le y.2
  have := hm.1
  exact ⟨hL,hR,by unfold valid; omega⟩

theorem form_eq (F : Type u) [Field F] (hk : 0 < k) (ha : A+H ≤ k*m) (hb : B+K+H ≤ k*n)
    (x : left A H k) (y : right B H K k) (z : output A B H K k)
    (i j l : ℕ) (h1 : x.1.val/k ≤ i) (h2 : y.1.val/k ≤ j) (h3 : l ≤ z.1.val/k) :
    ((convolution F m n).prod (aux F H K)).form
       (select F H m k k x i) (select F H n k k y j)
       (select F H (m+n-1) k (2*k) z l) =
    if i+j=l then C (if matchTag x y z then 1 else 0) else 0 := by
  have key := valid_terms hk ha hb x y z h1 h2 h3
  by_cases h : i+j=l ∧ matchTag x y z
  · obtain ⟨hL,hR,hO⟩ := key h.1 h.2
    unfold select
    rw [dite_eq_left hL,dite_eq_left hR,dite_eq_left hO]
    erw [Tensor.at_pt]
    have := h.1
    have he : k*i+k*j=k*l := by rw [← Nat.mul_add,this]
    have hh := h.2.2
    have hp := h.2.1
    simp only [Tensor.prod,convolution,aux,entry,point,xpos,excess,ite_eq_left h.1,
      ite_eq_left h.2,map_one,one_mul]
    have h1' := hL.2.1
    have h2' := hR.2.1
    have h3' := hO.2.1
    unfold xpos at hp
    unfold excess at h1' h2' h3' hh
    erw [ite_eq_left (by omega)]
    simp
  · have hz : (if i+j=l then C (if matchTag x y z then (1:F) else 0) else 0) = 0 := by
      split_ifs <;> simp
      tauto
    rw [hz]
    unfold select
    split
    · rename_i hL
      split
      · rename_i hR
        split
        · rename_i hO
          erw [Tensor.at_pt]
          dsimp only [Tensor.prod,convolution,aux,entry,point,excess,xpos]
          by_cases he : i+j=l
          · have hk : k*i+k*j=k*l := by rw [← Nat.mul_add,he]
            have hm : ¬matchTag x y z := fun e => h ⟨he,e⟩
            have h1' := hL.2.1
            have h2' := hR.2.1
            have h3' := hO.2.1
            unfold matchTag xpos at hm
            unfold excess at h1' h2' h3' hm
            erw [ite_eq_left he,ite_eq_right (by omega)]
            simp
          · rw [ite_eq_right he]; simp
        · simp [Tensor.form]
      · simp [Tensor.form]
    · simp [Tensor.form]

end Lengthen

open Lengthen in
theorem lengthen (F : Type u) [Field F] [Infinite F] {H K k m n A B : ℕ}
    (hk : 0 < k) (ha : A+H ≤ k*m) (hb : B+K+H ≤ k*n) :
    Deg ((diag F k).prod ((convolution F m n).prod (aux F H K)))
      ((convolution F (A+k+1) (B+k+1)).prod (aux F (H-2*k) K)) := by
  refine Jets.inflate hk (fun x => x.1.val) (fun y => y.1.val) (fun z => z.1.val)
    (select F H m k k) (select F H n k k) (select F H (m+n-1) k (2*k))
    (fun (x : left A H k) (y : right B H K k) (z : output A B H K k) => if matchTag x y z then 1 else 0) (form_eq F hk ha hb) ?_
  intro x y z
  dsimp only [Tensor.prod,convolution,aux,matchTag]
  split_ifs <;> simp <;> omega

end BorderRank.Steering
