import BorderRank.Steering

/-!
# Finite adaptive splits and a maximal inequality

A binary split tree keeps both the ordinary and the exchange subtrees.
Sequential composition allows a different continuation at every leaf.
The maximal inequality below works directly with the mass surviving
every intermediate test. In particular no limit of stochastic processes
is used to control the prefixes.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

/-- A finite sequence of adaptive moves. Branch probability p is assigned
to the exchange subtree. -/
inductive Law (α : Type*) where
  | pure (x : α)
  | split (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (ordinary exchange : Law α)

namespace Law
open Finset
open scoped Classical
variable {α β : Type*}

def expect (μ : Law α) (f : α → ℝ) : ℝ :=
  match μ with
  | .pure x => f x
  | .split p _ _ l r => (1-p)*l.expect f + p*r.expect f

def bind (μ : Law α) (k : α → Law β) : Law β :=
  match μ with
  | .pure x => k x
  | .split p lo hi l r => .split p lo hi (l.bind k) (r.bind k)

@[simp] theorem expect_bind (μ : Law α) (k : α → Law β) (f : β → ℝ) :
    (μ.bind k).expect f = μ.expect (fun x => (k x).expect f) := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => simp only [bind,expect,hl,hr]

@[simp] theorem expect_const (μ : Law α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => rw [expect,hl,hr]; ring

theorem mono (μ : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g := by
  induction μ with
  | pure x => exact h x
  | split p lo hi l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left hr lo)

theorem nonneg (μ : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.expect f := by
  simpa using μ.mono (f := fun _ => 0) h

theorem expect_add (μ : Law α) (f g : α → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => rw [expect,expect,expect,hl,hr]; ring

theorem expect_sub (μ : Law α) (f g : α → ℝ) :
    μ.expect (fun x => f x - g x) = μ.expect f - μ.expect g := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => rw [expect,expect,expect,hl,hr]; ring

theorem expect_mul (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun x => c * f x) = c * μ.expect f := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => rw [expect,expect,hl,hr]; ring

theorem expect_div (μ : Law α) (f : α → ℝ) (c : ℝ) :
    μ.expect (fun x => f x / c) = μ.expect f / c := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr => rw [expect,expect,hl,hr]; ring

theorem expect_sum {ι : Type*} (μ : Law α) (s : Finset ι) (f : α → ι → ℝ) :
    μ.expect (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.expect (fun x => f x i) := by
  induction μ with
  | pure _ => rfl
  | split p lo hi l r hl hr =>
    simp only [expect,hl,hr,mul_sum,sum_add_distrib]

theorem expect_sq_add (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun x => (c + f x)^2) =
      c^2 + 2*c*μ.expect f + μ.expect (fun x => f x ^ 2) := by
  simp only [add_sq,expect_add,expect_const,expect_mul]

/-- Probability of passing every test at stages j,...,j+n inclusive. -/
def survive (next : ℕ → α → Law α) (test : ℕ → α → Prop) : ℕ → ℕ → α → ℝ
  | 0,j,x => if test j x then 1 else 0
  | n+1,j,x => if test j x then (next j x).expect (survive next test n (j+1)) else 0

variable {next : ℕ → α → Law α} {test : ℕ → α → Prop}

theorem survive_nonneg (n j : ℕ) (x : α) : 0 ≤ survive next test n j x := by
  induction n generalizing j x with
  | zero => simp only [survive]; split <;> norm_num
  | succ n ih =>
    rw [survive]
    split
    · exact (next j x).nonneg (ih (j+1))
    · exact le_rfl

/-- Maximal inequality for a process killed on failing any test.
The transition estimate is required only where the test passes. -/
theorem maximal {V : ℕ → α → ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ j < N, 0 ≤ c j)
    (hv : ∀ j ≤ N, ∀ x, 0 ≤ V j x)
    (hbad : ∀ j ≤ N, ∀ x, ¬test j x → 1 ≤ V j x)
    (hstep : ∀ j < N, ∀ x, test j x →
      (next j x).expect (V (j+1)) ≤ V j x + c j)
    {n j : ℕ} (ht : j+n ≤ N) (x : α) :
    1 - V j x - ∑ i ∈ Ico j (j+n), c i ≤ survive next test n j x := by
  induction n generalizing j x with
  | zero =>
    have hj : j ≤ N := by omega
    simp only [Nat.add_zero,Ico_self,sum_empty,sub_zero,survive]
    split
    · linarith [hv j hj x]
    · rename_i h; linarith [hbad j hj x h]
  | succ n ih =>
    by_cases hx : test j x
    · rw [survive, ite_eq_left hx, sum_eq_sum_Ico_succ_bot (by omega : j < j+n.succ)]
      let t := ∑ i ∈ Ico (j+1) (j+1+n), c i
      have h := (next j x).mono (f := fun y => 1 - V (j+1) y - t)
        (g := survive next test n (j+1)) (ih (j := j+1) (by omega))
      rw [expect_sub,expect_sub,expect_const,expect_const] at h
      rw [show j+n.succ = j+1+n by omega]
      unfold t at h
      linarith [hstep j (by omega) x hx]
    · have hn : 0 ≤ ∑ i ∈ Ico j (j+n.succ), c i :=
        sum_nonneg fun i hi => hc i (by have := mem_Ico.mp hi; omega)
      exact le_trans (by linarith [hbad j (by omega) x hx]) (survive_nonneg _ _ _)

/-- The scalar martingale maximal inequality. No independence between
successive splits is needed. -/
theorem maximal_sq {f : ℕ → α → ℝ} {v : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 < B) (hv : ∀ j < N, 0 ≤ v j)
    (havg : ∀ j < N, ∀ x, |f j x| ≤ B →
      (next j x).expect (fun y => f (j+1) y - f j x) = 0)
    (hsq : ∀ j < N, ∀ x, |f j x| ≤ B →
      (next j x).expect (fun y => (f (j+1) y - f j x)^2) ≤ v j)
    (x : α) :
    1 - (f 0 x)^2/B^2 - (∑ j ∈ range N, v j)/B^2 ≤
      survive next (fun j x => |f j x| ≤ B) N 0 x := by
  have h := maximal (next := next) (test := fun j x => |f j x| ≤ B) (N := N)
    (V := fun j x => (f j x)^2/B^2) (c := fun j => v j/B^2)
    (fun j hj => div_nonneg (hv j hj) (sq_nonneg _)) (fun _ _ _ => by positivity)
    (fun j _ y hy => by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (f j y)]
      exact pow_le_pow_left₀ hB.le (le_of_not_ge hy) 2)
    (fun j hj y hy => by
      rw [expect_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h := (next j y).expect_sq_add (f j y) (fun z => f (j+1) z - f j y)
      simp only [add_sub_cancel, havg j hj y hy,mul_zero,add_zero] at h
      linarith [hsq j hj y hy])
    (show 0+N ≤ N by omega) x
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range,div_eq_mul_inv,← sum_mul] using h

end Law
end BorderRank.Steering
