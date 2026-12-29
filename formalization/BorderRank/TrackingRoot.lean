import BorderRank.TrackingRegion

/-! Initial conditions, and nonnegative requested logarithmic widths
for every integer translation used in the averaging argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tracking.Region
open Real Steering Steering.GoodPath.Shape Tripod Tripod.Sharing
open scoped Classical
universe u
variable {F : Type u} [Field F] {α : ℝ} {M d J : ℕ} {b : ℕ → ℕ}
    (w : Region F α M d J b)

def shifted (t : ℤ) := w.source + (t:ℝ) • Move.unit 0
def pool (t : ℤ) := dot (prices w.dir.z) (w.shifted t)
def missing (i : ℕ) (t : ℤ) := w.shifted t - site α (w.idx i)
def band := w.terrain.zone 0 w.a.R origin

theorem first_site : w.time 0 = 3*(w.a.R:ℝ)^2 ∧ w.cross 0 = 0 := by
  have eq : w.source-site α (w.idx 0) = (3*(w.a.R:ℝ)^2) • side w.dir.z := by
    rw [source,top,idx,Nat.sub_zero,Nat.cast_add,add_sub_cancel_left]
  rw [time,cross,eq,dot_smul,price_normalized _ w.dir.positive w.dir.normalized,
    off_smul,(side_coord _).2,mul_one,mul_zero]
  exact ⟨rfl,rfl⟩

theorem centered : w.terrain.center 0 origin = 0 := by
  change offset w.dir 0 - w.cross 0 = 0
  simp [offset,imbalance,longRate,w.first_site.2]

theorem in_band {t : ℤ} : t ∈ w.band ↔ |(t:ℝ)| ≤ 10^12*w.a.R := by
  rw [band,Terrain.zone,Terrain.mem_grid,w.centered]
  change |1*(t:ℝ)-0| ≤ _ ↔ _
  simp

theorem ready : w.terrain.Safe 0 0 (w.terrain.radius d) 0 origin := by
  have u := w.first_site.1
  have l : w.terrain.due 0 0 (w.terrain.center 0 origin) = 3*(w.a.R:ℝ)^2 := by
    rw [Terrain.due,w.centered,mul_zero,Nat.cast_zero,zero_mul,add_zero,sub_zero]
    exact u
  refine ⟨w.a.leR,by rw [Nat.zero_add];exact le_rfl,by rw [Nat.zero_add];exact le_rfl,?_,?_,?_,?_⟩
  · simp [Terrain.price,origin,dot]
  · simp [Terrain.long,imbalance,origin,longRate]
  · rw [l]
    change 2*(w.a.R:ℝ)^2 ≤ _
    linarith only [sq_nonneg (w.a.R:ℝ)]
  rw [l]
  change _ ≤ 4*(w.a.R:ℝ)^2
  linarith only [sq_nonneg (w.a.R:ℝ)]

theorem long_wire : w.source 2 = w.source 1 := by
  have c : side w.dir.z 2 = side w.dir.z 1 := by
    norm_num [dir,direction,side,Fin.reduceAdd];ring
  simp only [source,Pi.add_apply,Pi.smul_apply,c]
  rfl

theorem coordinates (i : ℕ) (t : ℤ) : Residual w.terrain i t (w.missing i t) := by
  have e : w.missing i t = (w.source-site α (w.idx i)) + (t:ℝ) • Move.unit 0 := by
    unfold missing shifted;abel
  constructor
  · change dot (prices w.dir.z) (w.missing i t) =
      w.time i + prices w.dir.z 0*(1*t)
    rw [e,dot_add,dot_smul,time]
    simp [dot,Move.unit,mul_comm]
  · change offset w.dir (w.missing i t) = w.cross i + 1*t
    rw [e,← sub_neg_eq_add,off_sub,show -((t:ℝ) • Move.unit 0) = (-(t:ℝ)) • Move.unit 0 by
      rw [neg_smul],off_smul,(unit_coord _).2,cross]
    ring
  change imbalance w.dir (w.missing i t) = _
  rw [dir,(orientation _ _ _).1]
  norm_num [missing,shifted,Move.unit,site,w.long_wire]

theorem largeR : (10:ℝ)^40 ≤ w.a.R :=
  w.a.kBig.trans (Nat.cast_le.mpr w.a.leR)

theorem roomR : 10^40*(w.a.R:ℝ) ≤ (w.a.R:ℝ)^2 := by
  linarith only [mul_le_mul_of_nonneg_right w.largeR (Nat.cast_nonneg w.a.R)]

theorem roomM : 4096*(w.a.R:ℝ)^2 ≤ M := by exact_mod_cast w.a.log_budget

theorem duration {t : ℤ} (ht : t ∈ w.band) {i : ℕ} (hi : i < w.a.count) :
    w.time i + prices w.dir.z 0 * (t:ℝ) ≤ w.a.A.L*log 2 := by
  have b := (w.times 0 i (by omega) hi.le).2
  rw [w.first_site.1,Nat.cast_zero,sub_zero] at b
  have e : (i:ℝ) ≤ (w.a.R:ℝ)^2 := by
    have u := hi.le.trans (Nat.mul_le_mul_left w.a.R w.a.leR)
    rw [← sq] at u
    exact_mod_cast u
  have p : prices w.dir.z 0 * (t:ℝ) ≤ 10^12*w.a.R := by
    have q := w.terrain.pSmall
    apply le_trans _ (w.in_band.mp ht)
    exact (mul_le_mul_of_nonneg_left (le_abs_self (t:ℝ)) (w.dir.price_nonneg 0)).trans
      (mul_le_of_le_one_left (abs_nonneg _) q)
  change _ ≤ (↑(32*w.a.R^2:ℕ):ℝ)*log 2
  push_cast
  linarith only [b,e,p,w.roomR,mul_le_mul_of_nonneg_left Clock.logtwo.1
    (sq_nonneg (w.a.R:ℝ)),sq_nonneg (w.a.R:ℝ)]

theorem wire_value {t : ℤ} (ht : t ∈ w.band) :
    0 ≤ w.shifted t 0 - allowance w.a.k ∧ 0 ≤ w.source 1 ∧
    M/2 ≤ w.pool t := by
  let B := (J:ℝ)+w.a.count
  have m : (M:ℝ) ≤ B := (Nat.cast_le.mpr w.lo).trans (le_add_of_nonneg_right (by positivity))
  have n : 0 ≤ B := (Nat.cast_nonneg _).trans m
  have c : (w.a.k:ℝ) ≤ w.a.R := Nat.cast_le.mpr w.a.leR
  have j : (M:ℝ)/4 ≤ w.top 0 ∧ (M:ℝ)/2 ≤ w.top 1 := by
    change (M:ℝ)/4 ≤ ((J+(w.a.count:ℝ))/2+ (J+(w.a.count:ℝ))^α)*log 2 ∧
      (M:ℝ)/2 ≤ (J+(w.a.count:ℝ))*log 2
    have e := mul_le_mul_of_nonneg_left Clock.logtwo.1 n
    have y := mul_nonneg (rpow_nonneg n α) (by linarith [Clock.logtwo.1] : 0 ≤ log 2)
    unfold B at *
    constructor <;>linarith only [m,e,y]
  have a : w.top 0 ≤ w.source 0 ∧ w.top 1 ≤ w.source 1 := by
    simp only [source,Pi.add_apply,Pi.smul_apply,smul_eq_mul,le_add_iff_nonneg_right]
    exact ⟨mul_nonneg (by positivity) (side_pos _ _).le,mul_nonneg (by positivity) (side_pos _ _).le⟩
  have y : 0 ≤ w.shifted t 0 - allowance w.a.k := by
    simp only [shifted,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Move.unit,ite_true,mul_one,allowance]
    linarith only [a,j,w.roomM,w.roomR,c,abs_le.mp (w.in_band.mp ht),w.largeR]
  have h : 0 ≤ w.source 1 := by linarith only [a,j,Nat.cast_nonneg (α:=ℝ) M]
  have h₀ : 0 ≤ w.shifted t 0 := by unfold allowance at y;linarith only [y,Nat.cast_nonneg (α:=ℝ) w.a.k]
  refine ⟨y,h,?_⟩
  have b : 1/2 ≤ prices w.dir.z 1 ∧ 1/2 ≤ prices w.dir.z 2 := by
    have b := w.a.block.arms w.lo
    have q := w.a.block.at_most_one w.lo w.hi
    rw [dir,(long_price b q).1,(long_price b q).2]
    have : 0 < beta α J := by linarith
    constructor <;>exact le_add_of_nonneg_right (by positivity)
  have u : w.shifted t 1 = w.source 1 := by simp [shifted,Move.unit]
  have v : w.shifted t 2 = w.source 1 := by simp [shifted,Move.unit,w.long_wire]
  rw [pool,dot,u,v]
  linarith only [a,j,mul_nonneg (w.dir.price_nonneg 0) h₀,
    mul_le_mul_of_nonneg_right b.1 h,mul_le_mul_of_nonneg_right b.2 h]

end BorderRank.Tracking.Region
