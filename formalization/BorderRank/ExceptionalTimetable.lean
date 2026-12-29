import BorderRank.ExceptionalMoments
import BorderRank.TripodRectSchedule
import BorderRank.SteeringMartingaleShapeConstants
import BorderRank.ExceptionalLimit

/-! # Integer lengths at phase boundaries for both exceptional-set tests

A single rounded histogram suffices for every boundary. The bias inside a
phase is free because the first halving compensates for the later ones. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar
open Shape (Direction)
variable {g : Direction} {r m n k : ℕ} {p c : ℝ} {H : Arms}

def Patch.dir (u : Patch H c) : Direction :=
  ⟨z H,c,u.pos,fun i => by linarith [u.low i,u.pos],fun i => by linarith [u.high i,u.pos],
    by rw [Fin.sum_univ_three]; exact z_sum _⟩

theorem Patch.regular (u : Patch H c) (hp : 10^40 ≤ p)
    (hl : Shape.nBound c ≤ p) (hc : 1/c ≤ p) : Regular p (z H) := by
  have hb := (norm_nonneg _).trans u.dir.price_le
  refine ⟨hp,u.dir.positive,u.dir.normalized,u.dir.proj_le.trans hl,u.dir.price_le.trans ?_,
    fun i => (one_div_le_one_div_of_le u.pos ?_).trans hc⟩
  · change 0 ≤ Shape.pBound c at hb
    change Shape.pBound c ≤ p
    unfold Shape.nBound at hl
    linarith
  linarith [u.low i,u.pos]

structure Histogram (g : Direction) (r : ℕ) where
  count : Size
  pos : ∀ i, 0 < count i
  low : ∀ i, (r:ℝ)*g.c ≤ count i
  tot : ∑ i, count i = r
  near : ∀ i, |(count i:ℝ)-r*g.z i| ≤ 2

theorem histogram (hr : 112 ≤ (r:ℝ)*g.c) : Nonempty (Histogram g r) := by
  have hs : ∑ i, (r:ℝ)*g.z i = r := by rw [← mul_sum,g.total,mul_one]
  obtain ⟨q,e,f⟩ := Targets.round (fun i => mul_nonneg (Nat.cast_nonneg r)
    (g.positive i).le) hs
  have low (i : Leg) : (r:ℝ)*g.c ≤ q i := by
    linarith only [mul_le_mul_of_nonneg_left (g.lower i) (Nat.cast_nonneg (α:=ℝ) r),
      hr,abs_le.mp (f i)]
  refine ⟨⟨q,fun i => ?_,low,e,f⟩⟩
  exact_mod_cast show (0:ℝ) < q i by linarith only [low i,hr]

namespace Histogram
variable (v : Histogram g r)

def lens (j : ℕ) : Size := fun i => 2^j*v.count i + if i=0 then 1 else 0

theorem profile (j : ℕ) : Profile (2^j*r) (v.lens j) := by
  constructor
  · intro i
    have hi := v.pos i
    unfold lens
    positivity
  simp [lens,sum_add_distrib,← mul_sum,v.tot]

theorem fits (hm : 2 ≤ m) (j : ℕ) :
    GoodPath.Fits (2^j) (2^(m-1)*2^j) (2^m*(r*2^j)) (r*2^j) g.z
      (v.lens (j+m)) (v.lens j) := by
  refine ⟨by rw [show 2^m*(r*2^j) = 2^(j+m)*r by rw [pow_add];ring]; exact v.profile _,
    by rw [mul_comm]; exact v.profile _,?_,?_⟩
  · intro i
    refine ⟨(2^m-1)*v.count i,?_⟩
    have hh : 1 ≤ 2^m := one_le_pow₀ (by decide)
    simp only [lens,pow_add,← mul_assoc]
    have eq : 2^j*2^m = 2^j + 2^j*(2^m-1) := by
      rw [← mul_one_add, Nat.add_sub_cancel' hh]
    rw [eq]
    ring
  intro i
  have he : (v.lens (j+m) i:ℝ)-v.lens j i -
      ((↑(2^m*(r*2^j):ℕ):ℝ) - (↑(r*2^j:ℕ):ℝ))*g.z i =
      (2^m-1:ℝ)*2^j*((v.count i:ℝ)-r*g.z i) := by
    unfold lens
    push_cast
    rw [pow_add]
    ring
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 2))) (by positivity))]
  have hm1 : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  apply (mul_le_mul_of_nonneg_left (v.near i) (mul_nonneg (sub_nonneg.mpr hm1) (by positivity))).trans
  push_cast
  have hs : (2:ℝ)^m = 2^(m-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hs]
  linarith only [show 0 ≤ (2:ℝ)^(m-1)*2^j by positivity,
    show 0 ≤ (2:ℝ)^j by positivity]

theorem phase (hr : 112 ≤ (r:ℝ)*g.c) (hm : 2 ≤ m)
    (j : ℕ) {d : Triple} (hd : total d = 0) (he : ‖d‖ ≤ g.c) :
    Nonempty (Rect.Schedule g (r:=r) (v.lens (j+m)) (v.lens j) d
      ((m:ℝ)*log 2) ((m:ℝ)/r)) :=
  Rect.schedule hm hr (by positivity) hd he (v.fits hm j)

theorem enough (i : Leg) (j : ℕ) : (2:ℝ)^j*r*g.c ≤ v.lens j i := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (v.low i) (pow_pos (by norm_num : (0:ℝ)<2) j).le).trans
  exact_mod_cast (Nat.le_add_right (2^j*v.count i) (if i=0 then 1 else 0))

theorem window (hr : 112 ≤ (r:ℝ)*g.c) (hp : 2 ≤ p*g.c)
    (j n : ℕ) :
    2 ≤ v.lens j 0 ∧ ∀ i, (↑(2^(j+n)*r+1:ℕ):ℝ)*exp (-((n:ℝ)*log 2)) ≤ p*v.lens j i := by
  have hn : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h₁ : 112 ≤ (2:ℝ)^j*r*g.c := by
    rw [mul_assoc]
    exact hr.trans (le_mul_of_one_le_left (by linarith only [hr]) hn)
  constructor
  · exact_mod_cast show (2:ℝ) ≤ v.lens j 0 by linarith only [h₁,v.enough 0 j]
  intro i
  have pp : 0 < p := pos_of_mul_pos_left (show 0 < p*g.c by linarith only [hp]) g.pos.le
  push_cast
  rw [exp_neg,exp_nat_mul,exp_log (by norm_num),pow_add]
  have le : (2:ℝ)^j*r ≥ 1 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left g.c_le
      (show 0 ≤ (2:ℝ)^j*r by positivity)]
  have he : ((2:ℝ)^j*2^n*r+1)*(2^n)⁻¹ = 2^j*r+(2^n)⁻¹ := by field_simp
  rw [he]
  have eq : ((2:ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left (v.enough i j) pp.le,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^j*r by positivity),le,eq]

end Histogram
end BorderRank.Exceptional.Stop
