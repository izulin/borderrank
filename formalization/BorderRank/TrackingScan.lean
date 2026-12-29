import BorderRank.TrackingEngine

/-! A finite stopping inequality. When several tests overlap, charge
each pair to the later test. A common fraction of the available
payment at each test then fits below the stopping value. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Finset
open scoped Classical
variable {r n b : ℕ} {δ η : ℝ} {v : Triple}

namespace Scan

abbrev Pay := ℕ → Position → ℝ

def next (a : Pattern v r) (δ : ℝ) (m : ℕ → ℕ) (f : Pay)
    (i j : ℕ) (x : Position) := (a.law δ (m j - m i) x).expect (f j)

def future (a : Pattern v r) (δ : ℝ) (b : ℕ) (m : ℕ → ℕ) (f : Pay)
    (i : ℕ) (x : Position) := ∑ j ∈ Ico (i+1) b, next a δ m f i j x

def net (a : Pattern v r) (δ η : ℝ) (b : ℕ) (m : ℕ → ℕ)
    (f : Pay) (s : ℕ → Position → Prop) : Pay :=
  fun i x => f i x - η * mark (s i x) * future a δ b m f i x

theorem portion {a d e u w : ℝ} (p : 0 ≤ η) (q : η ≤ 1) (now : a ≤ u)
    (later : η*d ≤ u) (larger : d ≤ e) (on : w = 1 ∨ w = 0 ∧ a=0) :
    η * (a-η*w*e+d) ≤ u := by
  rcases on with h | ⟨h,rfl⟩
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_left now p,
      mul_le_mul_of_nonneg_left later (sub_nonneg.mpr q),
      mul_le_mul_of_nonneg_left larger (sq_nonneg η)]
  simpa [h] using later

theorem first {i : ℕ} (hi : i < b) (f : ℕ → ℝ) :
    (∑ j ∈ Ico i b, f j) = f i + ∑ j ∈ Ico (i+1) b, f j := by
  rw [sum_Ico_eq_add_neg f hi.le,sum_Ico_eq_add_neg f hi,sum_range_succ]
  ring

theorem stopping (a : Pattern v r) (p : 0 ≤ η) (q : η ≤ 1)
    (m : ℕ → ℕ) (mono : ∀ i j, i ≤ j → j ≤ b → m i ≤ m j)
    (f u : Pay) (s : ℕ → Position → Prop)
    (pf : ∀ i < b, ∀ x, 0 ≤ f i x)
    (off : ∀ i < b, ∀ x, ¬ s i x → f i x = 0)
    (pu : ∀ i ≤ b, ∀ x, 0 ≤ u i x)
    (cash : ∀ i < b, ∀ x, f i x ≤ u i x)
    (delay : ∀ i < b, ∀ x, next a δ m u i (i+1) x ≤ u i x)
    {i : ℕ} (hi : i ≤ b) (x : Position) :
    η * (∑ j ∈ Ico i b, next a δ m (net a δ η b m f s) i j x) ≤ u i x := by
  let g := net a δ η b m f s
  have gn (j : ℕ) (hj : j < b) (y : Position) : g j y ≤ f j y := by
    have h : 0 ≤ future a δ b m f j y :=
      sum_nonneg (fun k hk => Law.nonneg _ (pf k (mem_Ico.mp hk).2))
    exact sub_le_self _ (mul_nonneg (mul_nonneg p (mark_pos _)) h)
  induction hi using Nat.decreasingInduction generalizing x with
  | self => simpa using pu b le_rfl x
  | of_succ i hi ih =>
    rw [first hi,show next a δ m g i i x = g i x by rw [next,Nat.sub_self];rfl]
    apply portion p q (cash i hi x) _ _ (w:=mark (s i x))
    · by_cases h : s i x
      · left;simp [mark,h]
      exact .inr ⟨by simp [mark,h],off i hi x h⟩
    · apply le_trans _ (delay i hi x)
      apply le_trans _ ((a.law δ (m (i+1)-m i) x).mono ih)
      rw [Law.expect_mul,Law.expect_sum]
      apply mul_le_mul_of_nonneg_left _ p
      apply sum_le_sum
      intro j hj
      obtain ⟨lo,hu⟩ := mem_Ico.mp hj
      have h₁ := mono i (i+1) (by omega) hi
      have h₂ := mono _ _ lo hu.le
      rw [next,show m j-m i=(m (i+1)-m i)+(m j-m (i+1)) by omega,a.append]
      exact le_rfl
    · exact sum_le_sum (fun j hj => Law.mono _ (gn j (mem_Ico.mp hj).2))

theorem starting (a : Pattern v r) (p : 0 ≤ η) (q : η ≤ 1)
    {A : Arena} (h : A.r = r)
    (m : ℕ → ℕ) (mono : ∀ i j, i ≤ j → j ≤ b → m i ≤ m j)
    (time : n+m b ≤ A.L)
    (f : Pay) (s : ℕ → Position → Prop)
    (pf : ∀ i < b, ∀ x, 0 ≤ f i x)
    (off : ∀ i < b, ∀ x, ¬ s i x → f i x = 0)
    {g : Pay} (pg : ∀ i y, g i y ∈ Set.Icc (0:ℝ) 1) (d : ℕ)
    (cash : ∀ i < b, ∀ x, f i x ≤ A.value g d (n+m i) x)
    (x : Position) :
    η * (∑ j ∈ range b, (a.law A.δ (m j) x).expect (net a A.δ η b m f s j)) ≤
      A.value g (d+1) n x := by
  subst r
  let u : Pay := fun i => a.allowed.test A.L A.δ (A.value g d) (n+m i)
  have pu (i : ℕ) (_ : i ≤ b) (y : Position) : 0 ≤ u i y :=
    (a.allowed.bounded _ _ (fun j z => A.bounded d j z pg) _ y).1
  have now (i : ℕ) (hi : i < b) (y : Position) : f i y ≤ u i y :=
    (cash i hi y).trans (a.allowed.now ..)
  have delay (i : ℕ) (hi : i < b) (y : Position) :
      next a A.δ m u i (i+1) y ≤ u i y := by
    have w := mono i (i+1) (by omega) hi
    have e := mono (i+1) b hi le_rfl
    have r := a.allowed.later (L:=A.L) A.δ (A.value g d)
      (n := n+m i) (k := m (i+1) - m i) (by omega) y
    rw [a.runs,show n+m i+(m (i+1)-m i) = n+m (i+1) by omega] at r
    exact r
  have b₀ := mono 0 b (by omega) le_rfl
  apply le_trans _ (A.accepts g d n x a.allowed)
  apply le_trans _ (a.allowed.later _ _ (n:=n) (k:=m 0) (by omega) x)
  rw [a.runs]
  apply le_trans _ ((a.law A.δ (m 0) x).mono (stopping a p q m mono f u s pf off pu now delay
    (Nat.zero_le b)))
  rw [Law.expect_mul,Law.expect_sum]
  have eq : Ico 0 b = range b := by ext j;simp
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ p
  exact sum_le_sum (fun j hj => by
    have h₁ := mono 0 j (by omega) (mem_range.mp hj).le
    rw [show m j=m 0+(m j-m 0) by omega,a.append]
    exact le_rfl)

end Scan
end BorderRank.Tracking
