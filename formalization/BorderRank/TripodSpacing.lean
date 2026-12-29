import BorderRank.Tripod

/-! The cost of a negative block. The two chains of spacing inequalities
must absorb the factor Q just once, at either positive offset. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real
variable {n : ℕ} {D : Fin n → ℝ} {Q : ℝ}

def Spaced (Q : ℝ) (D : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val = j.val+1 → 16*Q * D j ≤ D i

theorem chain (d : Spaced Q D) (h : 1 ≤ Q) {i j : Fin n} (le : j ≤ i) :
    (16*Q)^(i.val-j.val) * D j ≤ D i := by
  have p : 0 < Q := lt_of_lt_of_le zero_lt_one h
  generalize e : i.val-j.val = r
  induction r generalizing i with
  | zero =>
    have a : i = j := by omega
    simp [a]
  | succ r ih =>
    let k : Fin n := ⟨i.val-1,by omega⟩
    have ek : i.val = k.val + 1 := by dsimp [k]; omega
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (i:=k) (by omega) (by omega))
      (by positivity)).trans (d i k ek)

theorem cross {X Y Z q : Fin n → ℝ} (px : ∀ i, 0 ≤ X i) (py : ∀ i, 0 ≤ Y i)
    (pz : ∀ i, 0 ≤ Z i) (pq : ∀ i, 0 ≤ q i) (h : 1 ≤ Q)
    (b : ∀ i, X i * Y i * Z i ≤ Q * q i) (sy : Spaced Q Y) (sz : Spaced Q Z)
    {i j k : Fin n} (e : j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i)) :
    X i * Y j * Z k ≤ q i * (1/16:ℝ)^((i.val-j.val)+(i.val-k.val)) := by
  let r := (i.val-j.val)+(i.val-k.val)
  have p : 0 < Q := lt_of_lt_of_le zero_lt_one h
  have hq : Q ≤ Q^r := by
    have hr : 1 ≤ r := by dsimp [r]; omega
    exact (pow_one Q).symm.le.trans (pow_le_pow_right₀ h hr)
  apply le_of_mul_le_mul_left _ (show 0 < (16*Q)^r by positivity)
  calc
    _ = X i * ((16*Q)^(i.val-j.val) * Y j) * ((16*Q)^(i.val-k.val) * Z k) := by
      unfold r
      rw [pow_add]
      ring
    _ ≤ X i * Y i * Z i := by
      have := px i
      have := py i
      have := py j
      have := pz k
      gcongr
      · exact chain sy h e.1
      · exact chain sz h e.2.1
    _ ≤ Q * q i := b i
    _ ≤ Q^r * q i := mul_le_mul_of_nonneg_right hq (pq i)
    _ = _ := by
      rw [mul_pow,one_div,inv_pow]
      change _ = _ * (q i * ((16:ℝ)^r)⁻¹)
      field_simp

theorem adjusted {q : Fin n → ℝ} (pq : ∀ i, 0 < q i) (pd : ∀ i, 0 ≤ D i)
    (h : 1 ≤ Q) {g a : ℝ} (ha : 0 ≤ a) (ag : a ≤ g)
    (s : ∀ i j : Fin n, i.val = j.val+1 → 16*Q * (max 1 (q i/q j))^g * D j ≤ D i) :
    Spaced Q (fun i => D i / (q i)^a) := by
  intro i j e
  have hi := pq i
  have hj := pq j
  have p : 0 < Q := lt_of_lt_of_le zero_lt_one h
  have r : (q i / q j)^a ≤ (max 1 (q i/q j))^g := by
    apply (Real.rpow_le_rpow (by positivity) (le_max_right 1 (q i/q j)) ha).trans
    exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ag
  apply (le_div_iff₀ (by positivity : 0 < (q i)^a)).mpr
  calc
    _ = 16*Q * (q i / q j)^a * D j := by rw [Real.div_rpow hi.le hj.le]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left r (by positivity)) (pd j)).trans (s i j e)

end BorderRank.Tripod.Sharing
