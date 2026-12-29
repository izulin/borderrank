import BorderRank.Geometry
import BorderBlock
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial approximations from the thin product library give
Zariski degeneration over any infinite coefficient field. The proof
uses polynomial identity testing on the punctured affine line. -/
namespace BorderRank
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial
universe u
variable {K : Type u} [Field K]

@[reducible] def ofThin (T : ThinMatmul.Border.Tensor K) : Tensor K :=
  ⟨⟨T.L,T.M,T.R⟩,T.val⟩

theorem Test.curve {I : Format} {p : Coeff K I → K} (h : Test K I p)
    (a : Coeff K[X] I) :
    ∃ q : K[X], ∀ t : K, eval t q = p (fun i j k => eval t (a i j k)) := by
  induction h with
  | const c => exact ⟨C c, fun _ => eval_C⟩
  | coord i j k => exact ⟨a i j k, fun _ => rfl⟩
  | add _ _ ih il =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := il
    exact ⟨q+r, fun t => by rw [eval_add,hq,hr]⟩
  | mul _ _ ih il =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := il
    exact ⟨q*r, fun t => by rw [eval_mul,hq,hr]⟩

/-- The tensor obtained at zero lies in the orbit closure when all
nonzero parameters give linear images. No bound on pole order is needed. -/
theorem Deg.curve [Infinite K] {A B : Tensor K} (a : Coeff K[X] B.shape)
    (hz : ∀ i j k, eval 0 (a i j k) = B.val i j k)
    (hm : ∀ t : K, t ≠ 0 → ∃ f : Maps K A.shape B.shape,
        ∀ i j k, f.act A.val i j k = eval t (a i j k)) : A ⊵ B := by
  intro p hp vanish
  obtain ⟨q,hq⟩ := hp.curve a
  have he : X * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_X, eval_zero, hq]
    by_cases h : t = 0
    · rw [h, zero_mul]
    obtain ⟨f,hf⟩ := hm t h
    have e : f.act A.val = (fun i j k => eval t (a i j k)) :=
      funext fun i => funext fun j => funext (hf i j)
    rw [← e, vanish, mul_zero]
  have eq : (fun i j k => eval 0 (a i j k)) = B.val :=
    funext fun i => funext fun j => funext (hz i j)
  rw [← eq, ← hq, (mul_eq_zero.mp he).resolve_left X_ne_zero, eval_zero]

theorem ofThin_deg [Infinite K] {A B : ThinMatmul.Border.Tensor K}
    (h : ThinMatmul.Border.Deg A B) : ofThin A ⊵ ofThin B := by
  obtain ⟨f,r,hf⟩ := h
  have hl : ∀ i j k, ∃ q : K[X],
      A.form (f.x i) (f.y j) (f.z k) =
        X^r * C (B.val i j k) + X^(r+1) * q := fun i j k => hf i j k
  choose q hq using hl
  refine Deg.curve (fun i j k => C (B.val i j k) + X * q i j k) ?_ ?_
  · intro i j k
    simp
  intro t ht
  refine ⟨⟨fun i a => (t^r)⁻¹ * eval t (f.x i a), fun j b => eval t (f.y j b),
    fun k c => eval t (f.z k c)⟩, ?_⟩
  intro i j k
  calc
    _ = (t^r)⁻¹ * eval t (A.form (f.x i) (f.y j) (f.z k)) := by
      dsimp [Maps.act,ofThin,ThinMatmul.Border.Tensor.form]
      simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hq i j k, pow_succ, mul_assoc, ← mul_add, eval_mul, eval_pow, eval_X,
          inv_mul_cancel_left₀ (pow_ne_zero r ht)]

theorem ofThin_ranked [Infinite K] {n : ℕ} {T : ThinMatmul.Border.Tensor K}
    (h : ThinMatmul.Border.Ranked n T) : unitTensor K n ⊵ ofThin T :=
  ofThin_deg h

end
end BorderRank
