import BorderRank.TrackingScale

/-! Parameters of the discrete process in a moving window. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Levels
open Real Filter Steering
variable {α : ℝ} {M d : ℕ} (a : Levels α M d)

def R := a.b^d*a.k
def count := a.R*a.k

theorem kBig : (10:ℝ)^40 ≤ a.k := by
  have b : 1 ≤ a.b := by have := a.branch;omega
  have h := (Nat.le_mul_of_pos_right (10^40) (pow_pos b 2)).trans a.mesh
  exact_mod_cast h

theorem kpos : 1 ≤ a.k := Nat.cast_pos (α:=ℝ) |>.mp (by linarith [a.kBig])

theorem leR : a.k ≤ a.R := Nat.le_mul_of_pos_left _
  (pow_pos (show 0 < a.b by have := a.branch;omega) _)

theorem rp : 1 ≤ a.R := a.kpos.trans a.leR
theorem cp : 1 ≤ a.count := Nat.mul_pos a.rp a.kpos

theorem log_budget : 4096*a.R^2 ≤ M := by
  have h := pow_le_pow_left₀ (by positivity) a.small 2
  rw [sq_sqrt (Nat.cast_nonneg _),mul_pow,show (64:ℝ)^2=4096 by norm_num] at h
  exact_mod_cast h

include a in
theorem plenty : 128 ≤ M := by
  have := Nat.mul_le_mul_left 4096 (show 1 ≤ a.R^2 by have := a.rp;nlinarith)
  have := a.log_budget
  omega

theorem fewer : a.count < span α M := by
  have e := a.dim'
  have pk := a.block.spread_pos
  have u := mul_le_mul a.small e (Nat.cast_nonneg _) (sqrt_nonneg _)
  have h₀ : (1:ℝ) ≤ a.count := by exact_mod_cast a.cp
  apply Nat.le_floor
  unfold count R at h₀ ⊢
  push_cast at h₀ u ⊢
  linarith only [u,h₀]

def A : Arena where
  L := 32*a.R^2
  r := M^4
  δ := 1/(M:ℝ)^13
  base := by
    have p := a.plenty.trans (Nat.le_self_pow (by decide : 4 ≠ 0) M)
    let b := Classical.choice ( pattern_exists (direction (γ:=1) (by norm_num) le_rfl)
      rfl (by norm_num : |(0:ℝ)| ≤ 1/8) p)
    exact b.allowed

theorem tape : Tape a.A M :=
  ⟨a.plenty,by change 32*a.R^2 ≤ M;have := a.log_budget;omega,rfl,rfl⟩
theorem time : 4*a.A.L ≤ M := by
  change 4*(32*a.R^2) ≤ M
  have := a.log_budget
  omega

theorem mesh_size : 8*a.A.L ≤ a.A.r := by
  apply le_trans _ (Nat.le_self_pow (by decide : 4 ≠ 0) M)
  change 8*(32*a.R^2) ≤ M
  have := a.log_budget
  omega

theorem mesh_err : (a.A.L:ℝ)*a.A.r*a.A.δ ≤ 1 := by
  have t := a.tape
  have hp := t.pos
  rw [t.grid,← mul_div_assoc,div_le_iff₀ (by positivity),mul_one,one_mul]
  exact (by exact_mod_cast t.step_bound : (a.A.L:ℝ)*a.A.r ≤ (M:ℝ)^5).trans
    (pow_le_pow_right₀ (by exact_mod_cast hp) (by decide))

end BorderRank.Tracking.Levels
