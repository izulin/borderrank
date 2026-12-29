import BorderRank.TripodDiagonal
import BorderRank.Common

/-!
# Appendix C. Simultaneous restrictions and subtraction of negative terms

At t ≠ 0, each input map is scaled by a power of t. Removing the blocks
of negative degree gives polynomial coordinates. Closedness of spectral
sublevels at zero only needs polynomial identity testing on the punctured
affine line.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Polynomial Finset
universe u
variable {K : Type u} [Field K] {n : ℕ} {A : Fin n → Format}

def degree (i : Fin n) : ℕ := 3^i.val

theorem degree_le {i j : Fin n} (e : i ≤ j) : degree i ≤ degree j :=
  pow_le_pow_right₀ (by decide) e

theorem degree_lt {i j : Fin n} (e : i < j) : 2*degree i < degree j := by
  have t := pow_le_pow_right₀ (a:=3) (by decide) (show i.val+1 ≤ j.val from e)
  rw [pow_succ] at t
  unfold degree
  linarith only [t,show 0 < 3^i.val by positivity]

theorem negative (i j k : Fin n) :
    degree j + degree k < 2*degree i ↔ j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) := by
  constructor
  · intro less
    have b : j ≤ i := le_of_not_gt fun t => by have := degree_lt t; omega
    have c : k ≤ i := le_of_not_gt fun t => by have := degree_lt t; omega
    exact ⟨b,c,by by_contra! hh; rw [hh.1,hh.2] at less; omega⟩
  · rintro ⟨a,b,c|c⟩
    · have := degree_lt (lt_of_le_of_ne a c)
      have := degree_le b
      omega
    · have := degree_lt (lt_of_le_of_ne b c)
      have := degree_le a
      omega

theorem tied (i j k : Fin n) : degree j + degree k = 2*degree i ↔ i = j ∧ j = k := by
  constructor
  · intro e
    have a : j ≤ i := le_of_not_gt fun t => by have := degree_lt t; omega
    have b : k ≤ i := le_of_not_gt fun t => by have := degree_lt t; omega
    have c := mt (negative i j k).mpr (not_lt.mpr e.ge)
    grind
  · rintro ⟨rfl,rfl⟩; omega

def scalar (t : K) (i j k : Fin n) := (t^(2*degree i))⁻¹ * (t^degree j * t^degree k)

def scaled (t : K) (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) :
    Maps K W.shape (frame A) where
  x i a := (t^(2*degree i.1))⁻¹ * (f i.1).x i.2 a
  y j b := t^degree j.1 * (f j.1).y j.2 b
  z k c := t^degree k.1 * (f k.1).z k.2 c

theorem scaled_act (t : K) (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) (i j k) :
    (scaled t W f).act W.val i j k =
      scalar t i.1 j.1 k.1 * (joined W f).act W.val i j k := by
  simp only [Maps.act,scaled,scalar,joined,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

def correction (t : K) (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) (i j k : Fin n) :
    Coeff K (frame A) :=
  patch ((joined W f).act W.val) i j k
    (if degree j + degree k < 2*degree i then -scalar t i j k else 0)

theorem correction_price (s : Spectrum K) (t : K) (W : Tensor K)
    (f : ∀ i, Maps K W.shape (A i)) (i j k : Fin n) :
    s.f ⟨frame A,correction t W f i j k⟩ ≤
      if j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) then s.f (mixed W f i j k) else 0 := by
  simp only [← negative]
  split
  · exact patch_le s W f i j k _
  · rename_i e
    have z : correction t W f i j k = 0 := by funext _ _ _; simp [patch,correction,e]
    rw [z,s.zero]

def truncated (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) :
    Coeff K[X] (frame A) :=
  fun i j k =>
    if degree j.1 + degree k.1 < 2*degree i.1 then 0
    else X^(degree j.1+degree k.1-2*degree i.1) * C ((joined W f).act W.val i j k)

theorem truncated_nonzero (W : Tensor K) (f : ∀ i, Maps K W.shape (A i))
    (t : K) (ht : t ≠ 0) :
    atParam (truncated W f) t = (scaled t W f).act W.val +
      ∑ i, ∑ j, ∑ k, correction t W f i j k := by
  funext u v w
  simp only [Pi.add_apply,scaled_act,Finset.sum_apply,correction,patch]
  simp [atParam,truncated,apply_ite]
  split
  · intro h; omega
  · rename_i e
    rw [pow_sub₀ _ ht (le_of_not_gt e),pow_add,scalar]
    ring

theorem truncated_zero (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) :
    Block (atParam (truncated W f) 0) := by
  intro i j k e
  have ne := mt (tied i.1 j.1 k.1).mp e
  unfold atParam truncated
  split
  · rw [eval_zero]
  · rename_i h
    rw [eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]

theorem truncated_slice (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) (i : Fin n) :
    slice (atParam (truncated W f) 0) i = W.image (f i) := by
  apply congrArg (Tensor.mk (A i))
  funext a b c
  have eq : degree i + degree i = 2*degree i := by omega
  simp only [atParam,truncated,eq,lt_self_iff_false,ite_false,tsub_self,pow_zero,one_mul,eval_C]
  rfl

theorem closed_curve [Infinite K] (s : Spectrum K) {I : Format} (a : Coeff K[X] I)
    (c : ℝ) (bound : ∀ t, t ≠ 0 → s.f ⟨I,atParam a t⟩ ≤ c) :
    s.f ⟨I,atParam a 0⟩ ≤ c := by
  apply s.closed I c
  intro p hp vanish
  obtain ⟨q,hq⟩ := hp.curve a
  have pzero : X * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_X,eval_zero,hq]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    · erw [vanish _ (bound t ht),mul_zero]
  have zero := (mul_eq_zero.mp pzero).resolve_left X_ne_zero
  unfold atParam
  rw [← hq,zero,eval_zero]

/-- The cost of sharing an arbitrary source between several restrictions.
The estimate precedes all assumptions on relative prices or dimensions. -/
theorem simultaneous [Infinite K] (s : Spectrum K) (W : Tensor K)
    (f : ∀ i, Maps K W.shape (A i)) :
    ∑ i, s.f (W.image (f i)) ≤ s.f W + ∑ i, ∑ j, ∑ k,
      if j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i) then s.f (mixed W f i j k) else 0 := by
  have diag := diagonal_lower s _ (truncated_zero W f)
  simp_rw [truncated_slice] at diag
  apply diag.trans
  apply closed_curve
  intro t ht
  rw [truncated_nonzero W f t ht]
  refine (s.add _ _).trans (add_le_add (s.restrict W (scaled t W f)) ?_)
  apply (s.sum_le _).trans
  refine sum_le_sum fun i _ => (s.sum_le _).trans ?_
  refine sum_le_sum fun j _ => (s.sum_le _).trans ?_
  exact sum_le_sum fun k _ => correction_price s t W f i j k

end BorderRank.Tripod.Sharing
