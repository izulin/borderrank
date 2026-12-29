import BorderRank.ExceptionalHeat
import BorderRank.TripodFirst

/-! # A fixed-bias phase, with its full quadratic form
We retain all three correlations in unwhitened coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod.Capped Real Steering

variable {z d : Triple} {as : List Move} {p h ε : ℝ}

structure Regular (p : ℝ) (z : Triple) : Prop where
  big : 10^40 ≤ p
  pos : ∀ i, 0 < z i
  total : Steering.total z = 1
  proj_bound : normProj z ≤ p
  price_bound : ‖prices z‖ ≤ p
  lower : ∀ i, 1/z i ≤ p

theorem Regular.one (a : Regular p z) : 1 ≤ p := by linarith [a.big]
theorem Regular.zle (a : Regular p z) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_eq_abs,abs_of_pos (a.pos _)]
  have h := a.total
  unfold Steering.total at h
  fin_cases i <;> norm_num <;> linarith [a.pos 0,a.pos 1,a.pos 2]

def step (z : Triple) (x y : Position) := coordinate z y - coordinate z x

def cash (z : Triple) (h : ℝ) (x y : Position) := dot (prices z) (y.gain-x.gain) - h

def err (z : Triple) (h : ℝ) (x : Position) (u : Tracked) :=
  u.pos.gain - x.gain - gain z (h • z + Move.centered x u)

theorem path (a : Regular p z) (hh : 1 ≤ h) (ht : Move.duration as = h) (x : Position) :
    (Move.run as x).All (fun y => ‖step z x y‖ ≤ 4*p*h) := by
  apply all_imp (move_limit as x)
  intro y hy
  rw [ht] at hy
  have e : step z x y = proj z (y.gain-x.gain) + outChange x y := by
    rw [step,coordinate,coordinate,outChange,proj_sub]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  linarith only [proj_le z (y.gain-x.gain), out_bound x y,
    mul_le_mul a.proj_bound hy (norm_nonneg _) (zero_le_one.trans a.one),
    one_le_mul_of_one_le_of_one_le a.one hh]

theorem lifted {P : Position → Prop} {x : Position} (a : (Move.run as x).All P) :
    (Move.proxy as x).All (fun u => P u.pos) := by
  suffices ∀ u : Tracked, (Move.run as u.pos).All P →
      (Move.walk as u).All (fun y => P y.pos) from this _ a
  clear a
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun u h => ⟨ih (a.track u false) h.1,ih (a.track u true) h.2⟩

theorem pair_universal {α : Type*} {μ : Law α} {P Q : α → Prop} (u : μ.All P) (v : μ.All Q) :
    μ.All (fun x => P x ∧ Q x) := by
  induction μ with
  | pure _ => exact ⟨u,v⟩
  | split _ _ _ _ _ l r => exact ⟨l u.1 v.1,r u.2 v.2⟩

theorem step_err (a : Regular p z) (h : ℝ) (x : Position) {u : Tracked}
    (hu : total u.M = 0) :
    step z x u.pos = u.M + proj z (err z h x u) ∧
    cash z h x u.pos = dot (prices z) (err z h x u) := by
  have he : u.pos.gain-x.gain = gain z (h • z + Move.centered x u) + err z h x u :=
    (add_sub_cancel _ _).symm
  have q : total (h • z + Move.centered x u) = h := by
    rw [total_add,total_smul,a.total,Move.centered_total x u hu,mul_one,add_zero]
  constructor
  · have e : step z x u.pos = proj z (u.pos.gain-x.gain) + outChange x u.pos := by
      rw [step,coordinate,coordinate,outChange,proj_sub]
      abel
    rw [e,he,proj_add,proj_gain z _ a.pos a.total,q,Move.centered,outChange]
    abel
  rw [cash,he,dot_add,price_gain z _ a.pos a.total,q,add_sub_cancel_left]

structure Segment (p h ε : ℝ) (z : Triple) (as : List Move) : Prop extends Regular p z where
  time : Move.duration as = h
  mesh : Move.meshCost as ≤ ε
  reliable : Move.Reliable z as (2*ε)
  long : 1 ≤ h
  small : ε ≤ 1
  precise : p^4*h*ε ≤ 1

namespace Segment

variable (f : Segment p h ε z as)
include f

theorem nonneg : 0 ≤ ε := (Move.mesh_nonneg _).trans f.mesh
theorem one : 1 ≤ p := f.toRegular.one
theorem err_budget (x : Position) :
    (Move.proxy as x).Budget (fun u => ‖err z h x u‖) (2*ε) := by
  have hb := f.reliable 0 ⟨x,0⟩
  have e (u : Tracked) : Move.offset z (0+Move.duration as) u -
      Move.offset z 0 ⟨x,0⟩ = err z h x u := by
    rw [f.time]
    funext i
    simp only [Move.offset,err,gain,Move.centered,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  simp only [e] at hb
  exact hb

theorem err_mean (x : Position) :
    (Move.proxy as x).expect (fun u => ‖err z h x u‖) ≤ 1024*ε := by
  linarith only [(f.err_budget x).1]

theorem err_square (x : Position) :
    (Move.proxy as x).expect (fun u => ‖err z h x u‖^2) ≤ 10^9*ε := by
  have h₀ := f.nonneg
  have he := f.small
  have h₁ : exp (2*(2*ε)) ≤ 1 + 255*ε := by
    have hb := Law.exp_small (show 0 ≤ ε/2 by positivity) (by linarith)
    rw [show 2*(2*ε) = (8:ℕ)*(ε/2:ℝ) by norm_num;ring,exp_nat_mul]
    apply (pow_le_pow_left₀ (exp_pos _).le hb 8).trans
    have hn (n : ℕ) : ε^(n+1) ≤ ε := pow_le_of_le_one h₀ he (by omega)
    linear_combination 28*(hn 1) + 56*(hn 2) + 70*(hn 3) + 56*(hn 4) + 28*(hn 5) + 8*(hn 6) + hn 7
  have h₂ (v : ℝ) (hv : 0 ≤ v) : v^2 ≤ 1024^2*(exp (v/512)-1) := by
    rw [show v/512 = v/1024+v/1024 by ring,exp_add,← sq]
    linarith only [pow_le_pow_left₀ (show 0 ≤ v/1024+1 by positivity) (add_one_le_exp _) 2,hv]
  apply le_trans ((Move.proxy as x).mono
    (fun u => h₂ ‖err z h x u‖ (norm_nonneg _)))
  rw [Law.expect_mul,Law.expect_sub,Law.expect_const]
  linarith only [(f.err_budget x).2,h₁,h₀]

theorem cash_le (x : Position) :
    (Move.run as x).expect (fun y => |cash z h x y|) ≤ 3072*p*ε := by
  have pp := zero_le_one.trans f.one
  rw [← proxy_expect]
  have u (y : Tracked) (hy : total y.M = 0) : |cash z h x y.pos| ≤ 3*p*‖err z h x y‖ := by
    rw [(step_err f.toRegular h x hy).2]
    exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left f.price_bound (by norm_num)) (norm_nonneg _))
  apply le_trans (Law.mono_on (proxy_center as x) u)
  rw [Law.expect_mul]
  linarith only [mul_le_mul_of_nonneg_left (f.err_mean x) pp]

theorem mean (x : Position) (d : Triple) :
    (Move.run as x).expect (fun y => dot d (step z x y)) ≤ 3072*‖d‖*p*ε := by
  have pp := zero_le_one.trans f.one
  rw [← proxy_expect]
  have u (y : Tracked) (hy : total y.M = 0) :
      dot d (step z x y.pos) ≤ dot d y.M + (3*‖d‖*p)*‖err z h x y‖ := by
    rw [(step_err f.toRegular h x hy).1,dot_add]
    apply add_le_add_right
    have v := (proj_le z _).trans
      (mul_le_mul_of_nonneg_right f.proj_bound (norm_nonneg (err z h x y)))
    exact (le_abs_self _).trans ((dot_le _ _).trans
      ((mul_le_mul_of_nonneg_left v (by positivity)).trans_eq (by ring)))
  apply le_trans (Law.mono_on (proxy_center as x) u)
  rw [Law.expect_add,Law.expect_mul,avg_dot,avg_M]
  have e : dot d 0 = 0 := by simp [dot]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (f.err_mean x) (mul_nonneg (norm_nonneg d) pp)]

end Segment
end BorderRank.Exceptional.Planar
