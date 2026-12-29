import BorderRank.TrackingLengths

/-! Credit at adjacent elementary steps, using the same discrete
rounding convention as the stopping estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {A : Arena} {D u m d h k b : ℕ} {G : ℝ} {x : Position}
    (p : Tape A D) (hg : 0 ≤ G)

theorem credit_split (A : Arena) (D : ℕ) (G : ℝ) (d m : ℕ) :
    credit A D G d m = exp (-(debit D)) * credit A D G d (m+1) := by
  unfold credit
  rw [← mul_assoc,mul_comm (exp _),mul_assoc (G*_),← exp_add,Nat.cast_succ]
  congr 2
  ring

def follow (A : Arena) (a : Move) (x : Position) (q : Bool) :=
  Move.floorPos A.δ (a.advance x q)

namespace Tape

include p

theorem high : 128 ≤ A.r := p.rate ▸ (p.large.trans (Nat.le_self_pow (by decide : 4 ≠ 0) D))

theorem high6 : A.r ≤ D^6 := by
  rw [p.rate];exact Nat.pow_le_pow_right p.pos (by decide)

theorem cash (a : Allowed A.r) (hm : m ≤ A.L*A.r) (hx : Valid D m x) (v : ℝ) :
    Cash (state A D G d u m (a.poly h) x v) (2^h*(A.r/16)) :=
  ⟨(p.height_bound hm).2.2.1,fun i => (p.wire_bound hm (hx i).2.1).2,fun i _ => a.cash h i⟩

include hg

theorem split {l : Targets.Plan} {i : Fin 3}
    (a : Allowed A.r) (hu : u ≤ m) (hm : m+1 ≤ A.L*A.r) (hl : l.length+1 ≤ A.r)
    (hx : Valid D m x) {f : Position → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    let z := Targets.act (A.r-1+l.length) i
    Split (state A D G d u m (a.back h (i::l)) x
      ((1-z.θ)*f (follow A z x false)+z.θ*f (follow A z x true)))
      (fun q => state A D G d u (m+1) (a.back h l) (follow A z x q) (f (follow A z x q)))
      z D (A.r-1+l.length) (2^h) (fee D G) G := by
  have ml : m ≤ A.L*A.r := by omega
  have pr : 0 < A.r := by have := p.high;omega
  have ub := p.height_bound ml
  let z := Targets.act (A.r-1+l.length) i
  refine ⟨p.ten,by have := p.high6;omega,ub.2.1,(p.channel_bound hu ml).2,?_,
    a.back_size h l i pr,fun _ j => a.decrement h l i j,
    fun j => (p.wire_bound ml (hx j).2.1).1,rfl,?_,?_,?_,le_rfl⟩
  · intro j
    exact (a.poly_pos h pr j).trans_le (Nat.le_add_right ..)
  · intro q
    refine ⟨?_,?_,?_,rfl,fun i => (Move.floorPos_bounds p.posδ _ i).1⟩
    · change logReserve D (m+1) = logReserve D m-debit D
      unfold logReserve;push_cast;ring
    · change height D (m+1) = height D m - 4*D^30
      rw [height,height,Nat.mul_succ,Nat.sub_sub]
    change channel D u (m+1) = channel D u m + 2*D^30
    unfold channel
    rw [show m+1-u=m-u+1 by omega,Nat.mul_succ,Nat.add_assoc]
  · simp only [state]
    rw [credit_split A D G d m]
    exact le_of_eq (by ring)
  intro q
  obtain ⟨e,t⟩ := p.credit_bound hm hg d
  exact ⟨mul_nonneg e (hf _).1,(mul_le_of_le_one_right e (hf _).2).trans t⟩

end Tape
end BorderRank.Tracking
