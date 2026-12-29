import BorderRank.TrackingStep

/-! Backward induction over the elementary moves of a halving. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {A : Arena} {D u m d n h b : ℕ} {G : ℝ}
    (p : Tape A D) (hg : 0 ≤ G)

def batchAt (A : Arena) (D : ℕ) (G : ℝ) (d u m : ℕ) (v : Sizes) (f : Position → ℝ) :=
  cluster D m (fun x => state A D G d u m v x (f x))

def roll (A : Arena) (l : Targets.Plan) (f : Position → ℝ) (x : Position) :=
  (Move.rounded A.δ (Targets.moves (A.r-1) l) x).expect f

theorem roll_range (A : Arena) (l : Targets.Plan) {f : Position → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (y : Position) : roll A l f y ∈ Set.Icc (0:ℝ) 1 := by
  let μ := Move.rounded A.δ (Targets.moves (A.r-1) l) y
  exact ⟨μ.nonneg (fun x => (hf x).1),
    (μ.mono (g:=fun _ => 1) (fun x => (hf x).2)).trans_eq (Law.expect_const ..)⟩

namespace Tape
include p hg

theorem unwind (a : Allowed A.r) (l : Targets.Plan) (hl : l.length ≤ A.r)
    (hu : u ≤ m) (hm : m+l.length ≤ A.L*A.r)
    {f : Position → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (end_ : Can g (fee D G) (batchAt A D G d u (m+l.length) (a.poly h) f) b) :
    Can g (fee D G) (batchAt A D G d u m (a.back h l) (roll A l f))
      (b+l.length*(D^60+N)) := by
  induction l generalizing m with
  | nil =>
    rw [a.done]
    rw [show roll A [] f = f by rfl];simpa using end_
  | cons i l ih =>
    rw [List.length_cons] at hl hm end_ ⊢
    rw [show m+(l.length+1)=m+1+l.length by omega] at end_
    have tail := ih (m:=m+1) (by omega) (by omega) (by omega) end_
    apply tail.step
    · intro y hy _
      obtain ⟨x,hx,rfl⟩ := cluster_eq hy
      let z := Targets.act (A.r-1+l.length) i
      have e : roll A (i::l) f x =
          (1-z.θ)*roll A l f (follow A z x false)+z.θ*roll A l f (follow A z x true) := by
        rw [roll,Targets.moves,Move.rounded_step]
        rfl
      rw [e]
      apply Action.split (p.split hg a hu (by omega) hl hx (roll_range A l hf))
      intro q
      have t : z.time ≤ 1 :=
        (Targets.time_le _ _).trans ((div_le_one (by positivity)).mpr (by simp;positivity))
      exact p.in_cluster (by omega) (p.next t hx q) _
    unfold batchAt
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.add_le_add_right (p.cluster_count _ _) _) _).trans_eq
      (Nat.add_assoc ..)

theorem halve (a : Allowed A.r) (hu : u ≤ n*A.r) (hn : n < A.L)
    {f : Position → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (end_ : Can g (fee D G) (batchAt A D G d u ((n+1)*A.r) (a.poly (A.L-(n+1))) f) b) :
    Can g (fee D G) (batchAt A D G d u (n*A.r) (a.poly (A.L-n))
      (fun x => (Move.rounded A.δ a.move x).expect f))
      (b+A.r*(D^60+N)) := by
  have e : n*A.r+a.val.length = (n+1)*A.r := by rw [a.property.1,Nat.succ_mul]
  have q := p.unwind hg a a.val a.property.1.le hu
    (e.le.trans (Nat.mul_le_mul_right _ hn)) hf (by rw [e];exact end_)
  rw [a.whole,show A.L-(n+1)+1=A.L-n by omega,a.property.1] at q
  rw [Allowed.move,Targets.halving,a.property.1];exact q

end Tape
end BorderRank.Tracking
