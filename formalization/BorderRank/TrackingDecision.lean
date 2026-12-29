import BorderRank.TrackingRenew

/-! A halving boundary is a decision between continuing with the same
polynomial and restarting with another one. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {A : Arena} {D u m d n h b : ℕ} {G : ℝ} {f : Scan.Pay}
    (p : Tape A D) (hg : 0 ≤ G) (hf : ∀ i y, f i y ∈ Set.Icc (0:ℝ) 1)

def chooseList (A : Arena) (f : Scan.Pay) (d n : ℕ) (x : Position) :=
  (A.selects f d n x).choose

def selected (A : Arena) (f : Scan.Pay) : ℕ → ℕ → Position → Allowed A.r
  | 0,_,_ => A.base
  | d+1,n,x => chooseList A f d n x

def initial (A : Arena) (D : ℕ) (G : ℝ) (f : Scan.Pay) (d n : ℕ) (x : Position) :=
  state A D G d (n*A.r) (n*A.r) ((selected A f d n x).poly (A.L-n)) x (A.value f d n x)

def waiting (A : Arena) (D : ℕ) (G : ℝ) (f : Scan.Pay) (d u n : ℕ) (a : Allowed A.r) :=
  batchAt A D G (d+1) u (n*A.r) (a.poly (A.L-n)) (a.test A.L A.δ (A.value f d) n)

def blockCost (A : Arena) (D N b : ℕ) := D^60*b+(A.r+1)*(D^60+N)

def perform (A : Arena) (D : ℕ) (G : ℝ) (g : Goal F N) (f : Scan.Pay) (d b : ℕ) :=
  ∀ n ≤ A.L, ∀ x, Valid D (n*A.r) x →
    Can g (fee D G) [initial A D G f d n x] b

namespace Tape

include p

theorem restart_all (h : perform A D G g f d b) (hn : n ≤ A.L) :
    Can g (fee D G) (cluster D (n*A.r) (initial A D G f d n)) (D^60*b) := by
  have a := Can.many (positions D (n*A.r)) _ (fun x hx => h n hn x (listed hx))
  exact a.weaken (List.Subset.refl _) (Nat.mul_le_mul_right _ (p.count _))

include hg hf

theorem replay (h : perform A D G g f d b) (a : Allowed A.r) (hu : u ≤ n*A.r) (hn : n ≤ A.L) :
    Can g (fee D G) (waiting A D G f d u n a) ((A.L-n+1)*blockCost A D N b) := by
  have size_bound (n : ℕ) : (waiting A D G f d u n a).length ≤ D^60 :=
    p.cluster_count _ _
  have reward (n : ℕ) (x : Position) := A.bounded d n x hf
  induction hn using Nat.decreasingInduction with
  | self =>
    have s := p.restart_all h (le_refl _)
    apply s.step
    · intro v hv _
      obtain ⟨x,hx,rfl⟩ := cluster_eq hv
      have e : a.test A.L A.δ (A.value f d) A.L = A.value f d A.L := by
        rw [Allowed.test,Nat.sub_self];rfl
      rw [e]
      have u' := p.in_cluster le_rfl hx (initial A D G f d A.L)
      exact p.renew hg a _ hu le_rfl hx (reward _ _) u'
    rw [Nat.sub_self,zero_add,one_mul,blockCost,Nat.succ_mul]
    have := size_bound A.L
    omega
  | of_succ n hn ih =>
    have s := p.restart_all h hn.le
    have hu' : u ≤ (n+1)*A.r := hu.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have t := p.halve hg a hu hn (a.bounded _ _ reward _) (ih hu')
    apply (s.append t).step
    · intro v hv _
      obtain ⟨x,hx,rfl⟩ := cluster_eq hv
      let r := (Move.rounded A.δ a.move x).expect
        (a.test A.L A.δ (A.value f d) (n+1))
      have e : a.test A.L A.δ (A.value f d) n x = max (A.value f d n x) r := by
        unfold r Allowed.test
        rw [show A.L-n = A.L-(n+1)+1 by omega,Allowed.option]
      have le : n*A.r ≤ A.L*A.r := Nat.mul_le_mul_right _ hn.le
      rw [e]
      rcases le_total r (A.value f d n x) with h'|h'
      · rw [max_eq_left h']
        apply (p.renew hg a (selected A f d n x) hu le hx (reward n x)
          (s:=fun z => z ∈ cluster D (n*A.r) (initial A D G f d n))
          (p.in_cluster le hx _)).bigger
        exact fun _ hz => List.mem_append_left _ hz
      rw [max_eq_right h']
      exact .wait (List.mem_append_right _ (p.in_cluster le hx _))
    rw [show A.L-n+1=A.L-(n+1)+1+1 by omega]
    have le := size_bound n
    unfold blockCost
    simp only [Nat.succ_mul]
    omega

theorem one_more (h : perform A D G g f d b) :
    perform A D G g f (d+1) ((A.L+1)*blockCost A D N b) := by
  intro n hn x hx
  let a := chooseList A f d n x
  have e : A.value f (d+1) n x = a.test A.L A.δ (A.value f d) n x :=
    (A.selects f d n x).choose_spec
  apply (p.replay hg hf h a (le_refl (n*A.r)) hn).weaken
  · intro v hv
    rw [List.mem_singleton] at hv
    rw [hv,initial,selected,e]
    exact p.in_cluster (Nat.mul_le_mul_right _ hn) hx _
  exact Nat.mul_le_mul_right _ (by omega)

end Tape
end BorderRank.Tracking
