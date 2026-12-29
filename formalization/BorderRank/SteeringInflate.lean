import BorderRank.SteeringJets

/-!
A monomial can be replaced by k consecutive monomials at a cost of k
independent copies. Local jets give the maps over the field. Scaling
the new degrees by a formal parameter keeps just the top coefficient.
The tests only involve old exponents above the input floors and below the
output floor, so the result also applies to monomial ideals and quotients.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Jets
open Polynomial Finset ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {k N : ℕ} {A T : Tensor F}

theorem convolution_coeff (p q : F[X]) {d : ℕ} (h : d < N) :
    (∑ i : Fin N, ∑ j : Fin N,
      if i.val+j.val=d then p.coeff i.val*q.coeff j.val else 0) = (p*q).coeff d := by
  have rows (f : ℕ → ℕ → F) :
      (∑ i : Fin N, ∑ j : Fin N, f i.val j.val) = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N, f i j.val)]
    exact sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (f i) _)
  rw [rows (fun i j => if i+j=d then p.coeff i*q.coeff j else 0)]
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  symm
  trans ∑ i ∈ range (d+1), ∑ j ∈ range N, if i+j=d then p.coeff i*q.coeff j else 0
  · refine sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    rw [sum_eq_single_of_mem (d-i) (mem_range.mpr (by omega)),ite_eq_left (by omega)]
    intro j _ hj
    rw [ite_eq_right (by omega)]
  · apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right (by omega)]

theorem diag_form_prod (A : Tensor F) (l : Fin k × A.L → F[X])
    (m : Fin k × A.M → F[X]) (r : Fin k × A.R → F[X]) :
    ((diag F k).prod A).form l m r =
      ∑ i, A.form (fun x => l (i,x)) (fun y => m (i,y)) (fun z => r (i,z)) := by
  unfold Tensor.form Tensor.prod ThinMatmul.Border.diag
  dsimp only
  simp [Fintype.sum_prod_type,ite_and,ite_mul,apply_ite C]

variable {I : Type}

def poly (α : Fin k → F) (a : ℕ) (i : Fin k) := (lift α a).comp (X+C (α i))
def encode (α : Fin k → F) (N a : ℕ) (l : ℕ → I → F[X]) (i : Fin k) (x : I) :=
  ∑ j : Fin N, C ((poly α a i).coeff j.val) * l j.val x
def decode (α : Fin k → F) (hα : Function.Injective α) (w : ℕ) (r : ℕ → I → F[X])
    (i : Fin k) (x : I) :=
  ∑ j : Fin (w/k+1), C (weight α hα (w/k) w i j) * r j.val x

theorem one_order (α : Fin k → F) (i : Fin k) {u v w : ℕ}
    (l : ℕ → A.L → F[X]) (m : ℕ → A.M → F[X]) (r : ℕ → A.R → F[X])
    (z : F) (valid : ∀ a b c, u/k ≤ a → v/k ≤ b → c ≤ w/k →
       A.form (l a) (m b) (r c) = if a+b=c then C z else 0)
    (bound : w < N) (j : Fin (w/k+1)) :
    A.form (encode α N u l i) (encode α N v m i) (r j.val) =
    C (((poly α u i * poly α v i).coeff j.val) * z) := by
  rw [← convolution_coeff _ _ (show j.val < N by have := Nat.div_le_self w k; omega)]
  unfold encode
  rw [Tensor.left]
  simp_rw [Tensor.middle,sum_mul,_root_.map_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases ha : u/k ≤ a.val
  · by_cases hb : v/k ≤ b.val
    · rw [valid _ _ _ ha hb (by omega)]
      split <;> simp [mul_assoc]
    · have e : (poly α v i).coeff b.val = 0 := lift_zero α i (by omega)
      simp [e]
  · have e : (poly α u i).coeff a.val = 0 := lift_zero α i (by omega)
    simp [e]

theorem all_orders (α : Fin k → F) (hα : Function.Injective α) (hk : 0 < k)
    {u v w : ℕ} (hw : u+v ≤ w)
    (l : ℕ → A.L → F[X]) (m : ℕ → A.M → F[X]) (r : ℕ → A.R → F[X])
    (z : F) (valid : ∀ a b c, u/k ≤ a → v/k ≤ b → c ≤ w/k →
       A.form (l a) (m b) (r c) = if a+b=c then C z else 0)
    (bound : w < N) :
    ((diag F k).prod A).form (fun x => encode α N u l x.1 x.2)
      (fun y => encode α N v m y.1 y.2) (fun t => decode α hα w r t.1 t.2) =
    C (if u+v=w then z else 0) := by
  erw [diag_form_prod]
  dsimp only
  have h := product_moment α hα hk hw
  rw [show (if u+v=w then z else 0) = (if u+v=w then 1 else 0)*z by split <;> simp, ← h]
  unfold decode
  simp_rw [Tensor.right,one_order (A:=A) α _ l m r z valid bound,sum_mul,_root_.map_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold poly
  simp only [map_mul]
  ring

/-- Inflation of one exponent.  The three row families may discard
out-of-range coordinates by returning zero. -/
theorem inflate [Infinite F] (hk : 0 < k) (u : T.L → ℕ) (v : T.M → ℕ) (w : T.R → ℕ)
    (l : T.L → ℕ → A.L → F[X]) (m : T.M → ℕ → A.M → F[X]) (r : T.R → ℕ → A.R → F[X])
    (z : T.L → T.M → T.R → F)
    (src : ∀ x y t a b c, u x / k ≤ a → v y / k ≤ b → c ≤ w t / k →
       A.form (l x a) (m y b) (r t c) = if a+b=c then C (z x y t) else 0)
    (dst : ∀ x y t, T.val x y t = if u x + v y = w t then z x y t else 0) :
    Deg ((diag F k).prod A) T := by
  let N := (∑ t, w t)+1
  have bd (t : T.R) : w t < N :=
    Nat.lt_succ_of_le (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ t))
  let α : Fin k → F := fun i => Infinite.natEmbedding F i.val
  have hα : Function.Injective α := fun _ _ e => Fin.ext ((Infinite.natEmbedding F).injective e)
  refine ⟨⟨fun x a => X^(u x) * encode α N (u x) (l x) a.1 a.2,
      fun y b => X^(v y) * encode α N (v y) (m y) b.1 b.2,
      fun t c => X^(N-w t) * decode α hα (w t) (r t) c.1 c.2⟩, N, ?_⟩
  intro x y t
  dsimp only
  rw [Tensor.scale,← pow_add,← pow_add,dst]
  have ht := bd t
  by_cases hw : u x + v y ≤ w t
  · rw [all_orders (A:=A) α hα hk hw (l x) (m y) (r t) (z x y t) (src x y t) ht]
    by_cases h : u x + v y = w t
    · rw [show u x+v y+(N-w t)=N by omega]
      exact Agree.rfl _
    · rw [ite_eq_right h,map_zero,mul_zero]; exact Lead.zero
  · rw [ite_eq_right (by omega)]
    exact Lead.higher (by omega) _

end BorderRank.Steering.Jets
