import BorderRank.TrackingDecision

/-! An upper bound on the total number of rounding charges over all
runs, polynomial at every fixed depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {A : Arena} {D u m d n h b : ℕ} {G : ℝ} {f : Scan.Pay}
    (p : Tape A D) (hg : 0 ≤ G) (hf : ∀ i y, f i y ∈ Set.Icc (0:ℝ) 1)

def charges (d : ℕ) := 80*d+2

def payable (A : Arena) (D : ℕ) (G : ℝ) (g : Goal F N) (f : Scan.Pay) :=
  ∀ n ≤ A.L, ∀ x, Valid D (n*A.r) x → 0 < f n x →
    Action g (initial A D G f 0 n x) (fun _ => False) (fee D G)

namespace Tape

include p

theorem cost (hN : N ≤ D) (d : ℕ) :
    (A.L+1)*blockCost A D N (D^charges d) ≤ D^charges (d+1) := by
  have e : A.L+1 ≤ D^2 := by nlinarith [p.span,p.large]
  have k : A.r+1 ≤ D^5 := by
    rw [p.rate,pow_succ' D 4]
    have := Nat.mul_le_mul_right (D^4) p.ten
    have := p.ten.trans (Nat.le_self_pow (by decide : 4 ≠ 0) D)
    omega
  have j : D^60+N ≤ D^61 := by
    rw [show D^61 = D*D^60 by ring]
    have := Nat.mul_le_mul_right (D^60) p.ten
    have := hN.trans (Nat.le_self_pow (by decide : 60 ≠ 0) D)
    omega
  have hi : blockCost A D N (D^charges d) ≤ D^(67+charges d) := by
    have a := Nat.mul_le_mul k j
    rw [← Nat.pow_add,show 5+61=66 by rfl] at a
    have u : D^66 ≤ D^(66+charges d) := Nat.pow_le_pow_right p.pos (by omega)
    have v : D^(60+charges d) ≤ D^(66+charges d) := Nat.pow_le_pow_right p.pos (by omega)
    have w := Nat.mul_le_mul_right (D^(66+charges d)) p.ten
    unfold blockCost
    rw [← Nat.pow_add,show 67+charges d = (66+charges d)+1 by omega,pow_succ' D (66+charges d)]
    omega
  apply (Nat.mul_le_mul e hi).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right p.pos (by unfold charges;omega)

include hg hf

theorem simulate (hN : N ≤ D) (end_ : payable A D G g f) (d : ℕ) :
    perform A D G g f d (D^charges d) := by
  induction d with
  | zero =>
    intro n hn x hx
    have c := p.credit_bound (Nat.mul_le_mul_right _ hn) hg 0
    apply (Can.empty (g:=g) (e:=fee D G)).step
    · intro a ha pos
      rw [List.mem_singleton] at ha
      subst a
      change 0 < credit A D G 0 (n*A.r)*f n x at pos
      have l : 0 < f n x := pos_of_mul_pos_right pos c.1
      exact (end_ n hn x hx l).bigger (fun _ e => False.elim e)
    simp [charges]
    nlinarith [p.large]
  | succ d ih =>
    intro n hn x hx
    exact (p.one_more hg hf ih n hn x hx).weaken (List.Subset.refl _) (p.cost hN d)

theorem start (hN : N ≤ D) (end_ : payable A D G g f) (d : ℕ) :
    ∃ l y, initial A D G f d 0 origin ∈ l ∧ Schedule g l y ∧
      y ≤ (D:ℝ)^charges d * fee D G := by
  obtain ⟨l,k,r,h,b⟩ := p.simulate hg hf hN end_ d 0 (Nat.zero_le _) origin
    (by simpa using origin_valid D)
  have e := hg.trans (p.fee_le hg)
  exact ⟨l,_,h (by simp),r.schedule e,
    mul_le_mul_of_nonneg_right (by exact_mod_cast b) e⟩

end Tape
end BorderRank.Tracking
