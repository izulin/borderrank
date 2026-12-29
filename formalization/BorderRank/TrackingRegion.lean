import BorderRank.TrackingSizes

/-! Associate the targets of one numerical window to a terrain.
Targets are visited from larger to smaller input size. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape Tripod Tripod.Sharing
open scoped Classical
universe u

structure Region (F : Type u) [Field F] (α : ℝ) (M d J : ℕ) (b : ℕ → ℕ) where
  a : Levels α M d
  lo : M ≤ J
  hi : J ≤ 2*M
  pay : ∀ i, 1 ≤ b i
  contact : Contact F (widthArms (a.block.arms lo))

namespace Region
variable {F : Type u} [Field F] {α : ℝ} {M d J : ℕ} {b : ℕ → ℕ}
    (w : Region F α M d J b)

def dir : Direction := direction (w.a.block.arms w.lo) (w.a.block.at_most_one w.lo w.hi)

def idx (i : ℕ) := J+(w.a.count-i)

def top := site α (J+w.a.count)
def source := w.top + (3*(w.a.R:ℝ)^2) • side w.dir.z
def time (i : ℕ) := dot (prices w.dir.z) (w.source-site α (w.idx i))
def cross (i : ℕ) := offset w.dir (w.source-site α (w.idx i))

include w in
theorem jp : 0 < (J:ℝ) := by exact_mod_cast w.a.block.large.trans w.lo
theorem within : (beta α J-1/2)*w.a.k ≤ 2 := by
  have h := (w.a.block.reciprocal w.lo w.hi).2
  have pk := w.a.block.spread_pos
  refine (mul_le_mul h w.a.dim' (Nat.cast_nonneg _) (by positivity)).trans ?_
  field_simp;exact le_rfl

theorem cheap : prices w.dir.z 0 * w.a.k ≤ 8 := by
  have e := discount (w.a.block.arms w.lo) (w.a.block.at_most_one w.lo w.hi)
    w.a.block.spread_pos (w.a.block.reciprocal w.lo w.hi).2
  exact (mul_le_mul_of_nonneg_left w.a.dim' e.1).trans (by linarith only [e.2])

theorem times (i j : ℕ) (h : i ≤ j) (hj : j ≤ w.a.count) :
    ((j:ℝ)-i)/2 ≤ w.time j - w.time i ∧ w.time j - w.time i ≤ 3*((j:ℝ)-i) := by
  have hp : J ≤ w.idx j := by unfold idx;omega
  have t : w.idx j ≤ w.idx i := by unfold idx;omega
  have eq : (w.idx i:ℝ) - w.idx j = j-i := by
    have a : w.idx i + i = w.idx j + j := by unfold idx;omega
    linarith only [show (w.idx i:ℝ)+i=w.idx j+j by exact_mod_cast a]
  have e := time_drift (w.a.block.arms w.lo) (w.a.block.at_most_one w.lo w.hi)
    (by linarith [w.a.block.lower] : 0 ≤ α) w.a.block.upper.le w.jp
    (Nat.cast_le.mpr hp) (Nat.cast_le.mpr t) rfl
  rw [eq] at e
  rw [time,time,dot_sub,dot_sub,sub_sub_sub_cancel_left]
  exact e

theorem width_drift (i j : ℕ) (h : i ≤ j) (hj : j ≤ w.a.count) :
    (1-α)/4*((j:ℝ)-i) ≤ w.a.k*(w.cross i - w.cross j) ∧
    w.a.k*(w.cross i-w.cross j) ≤ 2*((j:ℝ)-i) := by
  have hp : J ≤ w.idx j := by unfold idx;omega
  have t : w.idx j ≤ w.idx i := by unfold idx;omega
  have eq : (w.idx i:ℝ) - w.idx j = j-i := by
    have a : w.idx i + i = w.idx j + j := by unfold idx;omega
    linarith only [show (w.idx i:ℝ)+i=w.idx j+j by exact_mod_cast a]
  have e := drift (w.a.block.arms w.lo) (w.a.block.at_most_one w.lo w.hi)
    (by linarith [w.a.block.lower] : 0 ≤ α) w.a.block.upper.le w.jp
    (Nat.cast_le.mpr hp) (Nat.cast_le.mpr t) w.a.block.spread_pos rfl
    (w.a.block.reciprocal w.lo w.hi).1 (w.a.block.reciprocal w.lo w.hi).2
  rw [eq] at e
  let r := offset w.dir (site α (w.idx j)) - offset w.dir (site α (w.idx i))
  have a : (1-α)*((j:ℝ)-i)/4 ≤ spread α M*r := e.1
  have b : spread α M*r ≤ (j:ℝ)-i := e.2
  have pr : 0 ≤ r := nonneg_of_mul_nonneg_right
    ((div_nonneg (mul_nonneg (sub_nonneg.mpr w.a.block.upper.le)
      (sub_nonneg.mpr (Nat.cast_le.mpr h))) (by norm_num)).trans a) w.a.block.spread_pos
  rw [cross,cross,off_sub,off_sub,sub_sub_sub_cancel_left]
  change _ ≤ (w.a.k:ℝ)*r ∧ (w.a.k:ℝ)*r ≤ _
  constructor <;>linarith only [a,b,mul_le_mul_of_nonneg_right w.a.dim pr,
    mul_le_mul_of_nonneg_right w.a.dim' pr]

def terrain : Terrain where
  g := w.dir
  c := rfl
  k := w.a.k
  b := w.a.b
  branch := w.a.branch
  scale := w.a.mesh
  cheap := w.cheap
  A := w.a.A
  mesh := w.a.mesh_size
  large := w.a.tape.high
  pos := w.a.tape.posδ
  error := w.a.mesh_err
  u := 1
  grid := by norm_num
  ε := (1-α)/4
  slope := by constructor <;>linarith [w.a.block.lower,w.a.block.upper]
  N := w.a.count
  fee := w.time
  width := w.cross
  score i := plain F α w.dir (w.idx i) (b (w.idx i))
  bounded i := by
    exact plain_bounded _ _ w.contact ((w.a.block.large.trans w.lo).trans (Nat.le_add_right ..)) (w.pay _)
  clock := w.times
  drift := w.width_drift

end Region
end BorderRank.Tracking
