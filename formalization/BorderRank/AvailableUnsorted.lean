import BorderRank.AvailableOverFields

/-! Theorems 4.1 and 4.2 for three sides in arbitrary order.
The symmetric exponent formula is the same one used in the
fixed-shape moment in Theorem 4.3. -/
noncomputable section
namespace BorderRank
open Real Tripod.Capped.Rect
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

namespace Manuscript

/-- Number of entries in the largest matrix. -/
def largest (a b c : ℕ) := max (a*b) (max (b*c) (c*a))

/-- The two largest logarithms differ by a factor of at most A. -/
def comparable (A : ℝ) (a b c : ℕ) : Prop :=
  log (max a (max b c) : ℕ) ≤ A * log (max (min a b) (max (min b c) (min c a)) : ℕ)

private theorem asLogPrice {x y z : ℕ} (pz : 0 < z) (zx : z ≤ x) (zy : z ≤ y) :
    price (log x) (log y) (log z) = logPrice x y z := by
  have lzx := log_le_log (by positivity) (Nat.cast_le.mpr zx)
  have lzy := log_le_log (by positivity) (Nat.cast_le.mpr zy)
  by_cases h : 1 < z
  · have p := log_pos (show (1:ℝ) < z by exact_mod_cast h)
    rw [price_sorted (p.trans_le lzx) (p.trans_le lzy) p lzx lzy,logPrice,
      curve_turn (log z) (log x) (log y)]
  have e : z = 1 := by omega
  have h : 0 ≤ log x * log y := mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  simp only [price,logPrice,e,Nat.cast_one,log_one,zero_mul,not_lt.mpr h,and_false,ite_false]
  apply max_eq_left
  exact max_le (by linarith [log_natCast_nonneg x]) (by linarith [log_natCast_nonneg y])

private theorem cmp {x y z : ℕ} {A : ℝ} (zx : z ≤ x) (zy : z ≤ y)
    (hA : 0 ≤ A) (h : comparable A x y z) : log x ≤ A*log y ∧ log y ≤ A*log x := by
  rw [comparable,max_eq_left zy,min_eq_right zy,min_eq_left zx,max_self,
    max_eq_left (le_min zx zy)] at h
  have p (n : ℕ) := log_natCast_nonneg n
  have v (a b : ℕ) (ab : a ≤ b) : log a ≤ log b := by
    rcases Nat.eq_zero_or_pos a with e|l
    · simpa only [e,Nat.cast_zero,log_zero] using p b
    exact log_le_log (by positivity) (Nat.cast_le.mpr ab)
  rcases le_total x y with l|l
  · rw [max_eq_right l,min_eq_left l] at h
    exact ⟨(v x y l).trans (h.trans (mul_le_mul_of_nonneg_left (v x y l)
      hA)),h⟩
  rw [max_eq_left l,min_eq_right l] at h
  exact ⟨h,(v y x l).trans (h.trans (mul_le_mul_of_nonneg_left (v y x l)
    hA))⟩

private theorem orient (K : Type u) [Field K] (a b c : ℕ)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    ∃ x y z : ℕ, 0 < z ∧ z ≤ x ∧ z ≤ y ∧
      price (log a) (log b) (log c) = logPrice x y z ∧ largest a b c = x*y ∧
      (∀ A, 0 ≤ A → comparable A a b c → log x ≤ A*log y ∧ log y ≤ A*log x) ∧
      ∀ r, borderRank (batch r (mm K a b c)) = borderRank (batch r (mm K x y z)) := by
  suffices ∃ x y z : ℕ, 0 < z ∧ z ≤ x ∧ z ≤ y ∧
      price (log a) (log b) (log c) = price (log x) (log y) (log z) ∧
      largest a b c = largest x y z ∧ (∀ A, comparable A a b c → comparable A x y z) ∧
      ∀ r, borderRank (batch r (mm K a b c)) = borderRank (batch r (mm K x y z)) by
    obtain ⟨x,y,z,hz,l,r,hp,hd,hc,hb⟩ := this
    refine ⟨x,y,z,hz,l,r,hp.trans (asLogPrice hz l r),hd.trans ?_,fun A hA h => cmp l r hA (hc A h),hb⟩
    apply max_eq_left
    exact max_le ((Nat.mul_le_mul_left y l).trans_eq (Nat.mul_comm y x)) ((Nat.mul_le_mul_right x r).trans_eq (Nat.mul_comm y x))
  rcases le_total c a with ca|ca
  · rcases le_total c b with cb|cb
    · exact ⟨a,b,c,pc,ca,cb,rfl,rfl,fun _ => id,fun _ => rfl⟩
    refine ⟨c,a,b,pb,cb,cb.trans ca,?_,?_,?_,?_⟩
    · exact price_turn (log c) (log a) (log b)
    · simp only [largest,max_comm,max_left_comm]
    · simp only [comparable,max_comm,max_left_comm,max_assoc,imp_self,implies_true]
    intro r
    rw [borderRank_batch,borderRank_batch,rotate_eq _ r c a b]
  rcases le_total a b with ab|ab
  · refine ⟨b,c,a,pa,ab,ca,?_,?_,?_,?_⟩
    · exact (price_turn (log a) (log b) (log c)).symm
    · simp only [largest,max_comm,max_left_comm]
    · simp only [comparable,max_comm,max_left_comm,imp_self,implies_true]
    intro r
    rw [borderRank_batch,borderRank_batch,rotate_eq _ r a b c]
  refine ⟨c,a,b,pb,ab.trans ca,ab,?_,?_,?_,?_⟩
  · exact price_turn (log c) (log a) (log b)
  · simp only [largest,max_comm,max_left_comm]
  · simp only [comparable,max_comm,max_left_comm,max_assoc,imp_self,implies_true]
  intro r
  rw [borderRank_batch,borderRank_batch,rotate_eq _ r c a b]

theorem all_rectangles (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type u} [Field K],
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → comparable A a b c →
        let P := exp (price (log a) (log b) (log c))
        (borderRank (mm K a b c):ℝ) ≤ C * P * (1+√(log (P/largest a b c))) := by
  obtain ⟨C,p,h⟩ := rectangles.{u} A ha
  refine ⟨C,p,?_⟩
  intro K _ a b c pa pb pc hcmp
  obtain ⟨x,y,z,pz,l,r,hp,hd,hc,hb⟩ := Manuscript.orient K a b c pa pb pc
  have eq := hb 1
  simp only [borderRank_batch,br_one] at eq
  dsimp only
  rw [hp,hd,Nat.cast_mul,borderRank_mm,eq,← borderRank_mm]
  exact h (K:=K) x y z pz l r (hc A (zero_le_one.trans ha) hcmp).1 (hc A (zero_le_one.trans ha) hcmp).2

end Manuscript
open Manuscript

theorem Available.all_shapes (av : Available) :
    ∃ l : ℝ, 0 < l ∧ ∀ {K : Type u} [Field K],
      ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → 0 < r →
        let P := exp (price (log a) (log b) (log c))
        r * P * (1+l * factor P (largest a b c) r)^((1:ℝ)/11550) ≤
          borderRank (batch r (mm K a b c)) := by
  obtain ⟨l,p,h⟩ := av.all_batches.{u}
  refine ⟨l,p,?_⟩
  intro K _ a b c r pa pb pc pr
  obtain ⟨x,y,z,pz,l,r',hp,hd,_,hb⟩ := Manuscript.orient K a b c pa pb pc
  dsimp only
  rw [hp,hd,Nat.cast_mul,hb]
  exact h (K:=K) x y z r pz l r' pr

end BorderRank
