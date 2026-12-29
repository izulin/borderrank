import BorderRank.TripodIteration

/-!
# Conversion laws needed by §3

All laws are explicit parameters. We do not identify tensor spaces differing
by an associator, or require that a zero tensor have a finite logarithmic gap.
-/

set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod
universe u

structure System (T : Type u) where
  f : T → ℝ
  gap : T → ℝ
  prod : T → T → T
  conv : ℕ → T → ℕ → T → Prop
  drop : ∀ {a b : ℕ} {X : T}, b ≤ a → conv a X b X
  comp : ∀ {a b d : ℕ} {X Y Z : T}, conv a X b Y → conv b Y d Z → conv a X d Z
  scale : ∀ {a b : ℕ} {X Y : T}, conv a X b Y → ∀ s : ℕ, conv (a*s) X (b*s) Y
  prodRight : ∀ {a b : ℕ} {X Y : T}, conv a X b Y → ∀ Z, conv a (prod X Z) b (prod Y Z)
  prodLeft : ∀ {a b : ℕ} {X Y : T}, conv a X b Y → ∀ Z, conv a (prod Z X) b (prod Z Y)
  f_mul : ∀ X Y, f (prod X Y) = f X * f Y
  gap_mul : ∀ {X Y}, 0 < f X → 0 < f Y → gap (prod X Y) = gap X + gap Y - 1
  gap_ge : ∀ {X}, 0 < f X → 1 ≤ gap X
  mono : ∀ {a b X Y}, conv a X b Y → (b:ℝ) * f Y ≤ (a:ℝ) * f X

namespace System
variable {T : Type u} (S : System T) {a b : ℕ} {X Y : T}

/-- Right-associated powers, with zero used only for the recursion. -/
def power (X : T) : ℕ → T
  | 0 => X
  | 1 => X
  | k+2 => S.prod X (power X (k+1))

theorem power_f (X : T) (k : ℕ) (hk : 0 < k) : S.f (S.power X k) = S.f X ^ k := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k ih =>
    cases k with
    | zero => simp [power]
    | succ k =>
      rw [power, S.f_mul, ih (Nat.succ_pos k), pow_succ _ (k+1), mul_comm]

theorem power_pos (hp : 0 < S.f Y) (k : ℕ) (hk : 0 < k) : 0 < S.f (S.power Y k) := by
  rw [S.power_f Y k hk]
  exact pow_pos hp _

theorem power_gap (hp : 0 < S.f Y) (hg : S.gap Y = 1) (k : ℕ) (hk : 0 < k) :
    S.gap (S.power Y k) = 1 := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k ih =>
    cases k with
    | zero => simpa [power] using hg
    | succ k =>
      rw [power, S.gap_mul hp (S.power_pos hp _ (Nat.succ_pos k)), hg, ih (Nat.succ_pos k)]
      norm_num

theorem reuse (hb : 0 < b) (h : S.conv a X b Y) (k : ℕ) (hk : 0 < k) :
    S.conv (copies a b k) (S.power X k) (b^2) (S.power Y k) := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k ih =>
    let s := ⌈(copies a b k : ℝ)/b⌉₊
    have stage : S.conv (copies a b (k+1)) X (copies a b k) Y :=
      S.comp (S.scale h s) (S.drop (copies_step a hb k))
    cases k with
    | zero => simpa [power, copies] using stage
    | succ k =>
      rw [power, power]
      exact S.comp (S.prodRight stage _) (S.prodLeft (ih (Nat.succ_pos k)) _)

theorem compress {K Z : T} (h : S.conv a X b Y) (z : S.conv b K 1 Z) :
    S.conv a (S.prod X K) 1 (S.prod Y Z) :=
  S.comp (S.prodRight h K) (S.prodLeft z Y)

theorem price_ge (hb : 0 < b) (hy : 0 < S.f Y) (h : S.conv a X b Y) :
    1 ≤ (a:ℝ)*S.f X / (b*S.f Y) :=
  (one_le_div (show 0 < (b:ℝ)*S.f Y by positivity)).mpr (S.mono h)

end System
end BorderRank.Tripod
