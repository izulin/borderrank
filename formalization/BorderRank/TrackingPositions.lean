import BorderRank.TrackingTape

/-! Rounding makes all intermediate positions lie in a common finite
set, even when the test at a halving boundary changes the next run. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical

def Valid (D m : ℕ) (x : Position) :=
  ∀ i, (∃ k : ℤ, x.gain i = k/(D:ℝ)^13) ∧ 0 ≤ x.gain i ∧ x.gain i ≤ 2*m

def origin : Position := ⟨0,0⟩

theorem origin_valid (D : ℕ) : Valid D 0 origin := fun i =>
  ⟨⟨0,by simp [origin]⟩,by simp [origin]⟩

def positions (D m : ℕ) : List Position :=
  ((Finset.univ : Finset (Position.State D (2*D^4))).toList.map
    (Position.readState D (2*D^4) 0)).filter (fun x => decide (Valid D m x))

def cluster (D m : ℕ) (f : Position → Node) := (positions D m).map f

namespace Tape
variable {A : Arena} {D u m d : ℕ} {G : ℝ} {x : Position}
    (p : Tape A D)

theorem listed {D m : ℕ} {x : Position} (h : x ∈ positions D m) : Valid D m x :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem cluster_eq {D m : ℕ} {f : Position → Node} {a : Node} (h : a ∈ cluster D m f) :
    ∃ x, Valid D m x ∧ a = f x := by
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h
  exact ⟨x,listed hx,e.symm⟩

include p

theorem posδ : 0 < A.δ := by rw [p.grid]; have := p.pos;positivity

theorem next {a : Move} (t : a.time ≤ 1) (h : Valid D m x) (b : Bool) :
    Valid D (m+1) (Move.floorPos A.δ (a.advance x b)) := by
  intro i
  obtain ⟨_,l,u⟩ := h i
  have s := l.trans (a.gain_mono x b i)
  have e := ((coord_le _ i).trans (a.advance_le x b))
  rw [Pi.sub_apply,abs_le] at e
  refine ⟨⟨⌊(a.advance x b).gain i/A.δ⌋,?_⟩,?_,?_⟩
  · simp only [Move.floorPos,p.grid,mul_one,div_eq_mul_inv,mul_comm]
  · apply mul_nonneg p.posδ.le
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg s p.posδ.le)
  refine (Move.floorPos_bounds p.posδ (a.advance x b) i).1.trans ?_
  push_cast
  linarith

theorem member (hm : m ≤ A.L*A.r) (h : Valid D m x) : x ∈ positions D m := by
  have b : Position.grid D (2*D^4) 0 x := by
    intro i
    obtain ⟨g,t,u⟩ := h i
    refine ⟨g,?_⟩
    have e : (m:ℝ) ≤ (D:ℝ)^5 := by exact_mod_cast hm.trans p.step_bound
    rw [Pi.zero_apply,sub_zero,abs_of_nonneg t]
    push_cast
    linarith only [u,e]
  obtain ⟨a,ha⟩ := Position.read_grid p.pos b
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,by simp,ha⟩,decide_eq_true h⟩

theorem in_cluster (hm : m ≤ A.L*A.r) (h : Valid D m x) (f : Position → Node) :
    f x ∈ cluster D m f := List.mem_map.mpr ⟨x,p.member hm h,rfl⟩

theorem count (m : ℕ) : (positions D m).length ≤ D^60 := by
  unfold positions
  refine List.length_filter_le _ _ |>.trans ?_
  unfold Position.State
  rw [List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Position.width]
  have h : 2*(2*D^4)+3 ≤ D^5 := by
    have h := p.ten.trans (Nat.le_self_pow (by decide : 4 ≠ 0) D)
    have k := Nat.mul_le_mul_right (D^4) p.ten
    rw [show D^5 = D*D^4 by ring]
    omega
  have e : (2*(2*D^4)+3)*D^14 ≤ D^19 := by
    exact (Nat.mul_le_mul_right (D^14) h).trans_eq (by ring)
  have a : 3 ≤ D^3 := (show 3 ≤ D by have := p.ten;omega).trans
    (Nat.le_self_pow (by decide) D)
  exact (Nat.mul_le_mul a (Nat.pow_le_pow_left e 3)).trans_eq
    (by rw [← Nat.pow_mul,← Nat.pow_add])

theorem cluster_count (m : ℕ) (f : Position → Node) : (cluster D m f).length ≤ D^60 := by
  rw [cluster,List.length_map]
  exact p.count _

end Tape
end BorderRank.Tracking
