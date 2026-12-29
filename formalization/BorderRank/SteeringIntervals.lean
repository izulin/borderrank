import BorderSquare

/-!
The auxiliary bivariate multiplication in Appendix E. The two indices on
a reader monomial are its excess total degree over K and its x exponent.
The omitted y exponent is K plus the excess minus the x exponent.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Polynomial Finset
universe u
variable {F : Type u} [Field F] {H K L b : ℕ}

abbrev Band (H K : ℕ) :=
  { w : Fin H × Fin (K+H) // w.2.val ≤ K + w.1.val }

def excess (w : Band H K) := w.val.1.val

def xpos (w : Band H K) := w.val.2.val

theorem excess_lt (w : Band H K) : excess w < H := w.val.1.isLt
theorem xpos_le (w : Band H K) : xpos w ≤ K + excess w := w.property

def point (d i : ℕ) (hd : d < H) (hi : i ≤ K+d) : Band H K :=
  ⟨(⟨d,hd⟩,⟨i,by omega⟩),hi⟩

theorem band_ext {a b : Band H K} (hd : excess a = excess b)
    (hi : xpos a = xpos b) : a = b :=
  Subtype.ext (Prod.ext (Fin.ext hd) (Fin.ext hi))

/-- Multiplication by a polynomial of degree less than H on I^K / I^(K+H). -/
@[reducible] def aux (F : Type u) [Field F] (H K : ℕ) : Tensor F where
  L := Band H 0
  M := Band H K
  R := Band H K
  val x y z := if excess x + excess y = excess z ∧ xpos x + xpos y = xpos z
    then 1 else 0

/-- Cropping the two inputs of a sparse product and mapping outputs by
summing over fibres. On a supported pair the sparse output is unique. -/
theorem fibre_map {A B : Tensor F} (xl : B.L → A.L) (ym : B.M → A.M)
    (read : B.R → A.R → Prop) [∀ z k, Decidable (read z k)]
    (ok : ∀ i j k,
      (∑ r : A.R, if read k r then A.val (xl i) (ym j) r else 0) = B.val i j k) :
    Deg A B := by
  refine ⟨⟨fun i => pt (xl i), fun j => pt (ym j),
    fun k r => if read k r then 1 else 0⟩, 0, ?_⟩
  intro i j k
  dsimp only
  rw [← ok]
  suffices A.form (pt (xl i)) (pt (ym j)) (fun r => if read k r then 1 else 0) =
      C (∑ r, if read k r then A.val (xl i) (ym j) r else 0) by
    rw [this]; exact Lead.exact _
  classical
  rw [Tensor.form, sum_eq_single_of_mem (xl i) (mem_univ _)]
  · rw [sum_eq_single_of_mem (ym j) (mem_univ _)]
    · simp [pt, mul_ite, map_sum, apply_ite C]
    · intro r _ hr; simp [pt, hr]
  · intro r _ hr; simp [pt, hr]

/-- Each enlarged reader input is within K+degree of some channel origin. -/
theorem channel_exists (hb : 0 < b) (y : Band H (b*K)) :
    ∃ j : Fin b, j.val*K ≤ xpos y ∧ xpos y - j.val*K ≤ K + excess y := by
  have hy := xpos_le y
  by_cases h : xpos y < b*K
  · have hk : 0 < K := Nat.pos_of_ne_zero (fun he => by simp [he] at h)
    have hl := (Nat.div_lt_iff_lt_mul hk).mpr h
    refine ⟨⟨xpos y / K, hl⟩, Nat.div_mul_le_self _ _, ?_⟩
    have hlt := Nat.mod_lt (xpos y) hk
    have eq := Nat.mod_add_div (xpos y) K
    dsimp
    rw [Nat.mul_comm (xpos y / K)]
    omega
  · refine ⟨⟨b-1,by omega⟩, ?_, ?_⟩ <;>
      have heq : b*K = (b-1)*K + K := by rw [← Nat.succ_mul, show (b-1).succ = b by omega]
    all_goals dsimp; omega

/-- Lemma E.2, first map. The same held input is used on all b channels. -/
theorem enlarge_interval (F : Type u) [Field F] (H K : ℕ) {b : ℕ} (hb : 0 < b) :
    Deg ((aux F H K).prod (ThinMatmul.Border.dot F b)) (aux F H (b*K)) := by
  choose channel hlo hhi using channel_exists (K:=K) (H:=H) hb
  let shift (y : Band H (b*K)) : Band H K :=
    point (excess y) (xpos y - (channel y).val*K) (excess_lt y) (hhi y)
  let read (z : Band H (b*K)) (r : Band H K × Fin b) :=
    excess r.1 = excess z ∧ xpos r.1 + r.2.val*K = xpos z
  let _ : ∀ z r, Decidable (read z r) := fun z r => by unfold read; infer_instance
  refine fibre_map (fun x => (x,())) (fun y => (shift y,channel y)) read ?_
  intro x y z
  change Band H 0 at x
  change Band H (b*K) at y z
  have he : excess (shift y) = excess y := rfl
  have hp : xpos (shift y) + (channel y).val*K = xpos y :=
    Nat.sub_add_cancel (hlo y)
  simp only [Tensor.prod, aux, ThinMatmul.Border.dot, he]
  by_cases eq : excess x + excess y = excess z ∧ xpos x + xpos y = xpos z
  · have hx := xpos_le x
    have hy := xpos_le (shift y)
    let out : Band H K := point (excess z) (xpos x + xpos (shift y)) (excess_lt z)
      (by omega)
    erw [sum_eq_single_of_mem (out,channel y) (mem_univ _)]
    · have hc : read z (out,channel y) := ⟨rfl, by
        change xpos x + xpos (shift y) + (channel y).val*K = xpos z
        omega⟩
      have hd : excess x + excess y = excess out := eq.1
      have hi : xpos x + xpos (shift y) = xpos out := rfl
      rw [ite_eq_left hc, ite_eq_left eq]; simp [hd,hi]
    · rintro ⟨r,j⟩ _ hne
      dsimp only
      by_cases hj : channel y = j
      · have hfail : ¬(excess x + excess y = excess r ∧ xpos x + xpos (shift y) = xpos r) :=
          fun hr => hne (Prod.ext (band_ext (hr.1.symm.trans eq.1) hr.2.symm) hj.symm)
        simp [hfail]
      · simp [hj]
  · rw [ite_eq_right eq]
    apply sum_eq_zero
    rintro ⟨r,j⟩ _
    dsimp only [read]
    by_cases hj : channel y = j
    · subst j
      by_cases hr : excess r = excess z ∧ xpos r + (channel y).val*K = xpos z
      · have hfail : ¬(excess x + excess y = excess r ∧ xpos x + xpos (shift y) = xpos r) :=
          by omega
        simp [hfail]
      · simp [hr]
    · simp [hj]

def offset (h : b*L + (b-1)*H ≤ K) (p : Band H L) (i : Fin b) : Band H K :=
  point (excess p) (i.val*(L+H) + xpos p) (excess_lt p) (by
    have le := xpos_le p
    have hi := i.isLt
    have hh := Nat.mul_le_mul_right H (show i.val ≤ b-1 by omega)
    have hl := Nat.mul_le_mul_right L (show i.val+1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at hl
    rw [Nat.mul_add]
    omega)

/-- Lemma E.2, reverse map. Disjoint translated reader strips. -/
theorem shrink_interval (F : Type u) [Field F] (h : b*L+(b-1)*H ≤ K) :
    Deg (aux F H K) ((aux F H L).prod (ThinMatmul.Border.dot F b)) := by
  refine Deg.select Prod.fst (fun i => offset h i.1 i.2)
    (fun j => offset h j.1 j.2) ?_
  rintro ⟨x,_⟩ ⟨y,i⟩ ⟨z,j⟩
  change Band H 0 at x
  change Band H L at y z
  change Fin b at i j
  change (if excess x + excess y = excess z ∧
    xpos x + (i.val*(L+H) + xpos y) = j.val*(L+H) + xpos z then (1:F) else 0) =
    (if excess x+excess y = excess z ∧ xpos x + xpos y = xpos z then 1 else 0) *
      (if i=j then 1 else 0)
  have hx := xpos_le x
  have hy := xpos_le y
  have hz := xpos_le z
  have hd := excess_lt z
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · have hle := Nat.mul_le_mul_right (L+H) (show i.val+1 ≤ j.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hle
    rw [ite_eq_right (by omega : i ≠ j),mul_zero,ite_eq_right (by omega)]
  · have he := Fin.ext eq
    subst j
    rw [ite_eq_left rfl, mul_one]
    congr 1
    apply propext
    omega
  · have hle := Nat.mul_le_mul_right (L+H) (show j.val+1 ≤ i.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hle
    rw [ite_eq_right (by omega : i ≠ j),mul_zero,ite_eq_right (by omega)]

end BorderRank.Steering
