import BorderRank.SteeringMartingaleProfiles
import BorderRank.SteeringMartingaleJoint
import BorderRank.SteeringTotals

/-! Coordinate windows for the square specialization. -/
noncomputable section
namespace BorderRank.Steering.GoodPath
open Real Clock Phase
set_option autoImplicit false
set_option maxHeartbeats 700000

def radius (B : ℝ) : ℕ := ⌈B+20⌉₊

theorem projection (x : Position) (i : Fin 3) :
    x.gain i - 4/9*(Move.start thirds x).price =
    -2/3*((Move.start thirds x).y i - Move.unit x.out i + 1/3) := by
  fin_cases i <;>
    norm_num [Move.start, Move.read, coordinate, proj, dot, prices, side, thirds,
      Fin.add_def] <;> ring

private theorem deviation {s L w B : ℝ} {x : Position} (hs : 1 ≤ s) (hw : 1 ≤ w)
    (ht : test (prices thirds) L B s w (Move.start thirds x)) (i : Fin 3) :
    |x.gain i - 4/9*paid L s| ≤ B + 5*s := by
  let u := Move.start thirds x
  have ps : 0 < s := by linarith
  have y (j) : |u.y j| ≤ s := by
    have h := shape_bound (show 0 < w by linarith) ht.1 j
    have a : 1 / √w ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr hw)
    rw [abs_div,abs_of_pos ps] at h
    exact (div_le_one ps).mp (h.trans a)
  have q (j k) : |u.y j * u.y k| ≤ s*s := by
    rw [abs_mul]; exact mul_le_mul (y j) (y k) (abs_nonneg _) ps.le
  have p : |potential (prices thirds) u.y s| ≤ 3*s := by
    rw [potential,abs_div,abs_of_pos (by positivity : 0 < 4*s),div_le_iff₀ (by positivity)]
    have h : prices thirds = fun _ => 3/4 := by funext j; norm_num [prices,thirds,side]
    rw [quad,h]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (q 1 2)).1,(abs_le.mp (q 1 2)).2,
      (abs_le.mp (q 2 0)).1,(abs_le.mp (q 2 0)).2,(abs_le.mp (q 0 1)).1,
      (abs_le.mp (q 0 1)).2,sq_nonneg s]
  have m : |Move.unit x.out i| ≤ 1 := by unfold Move.unit; split <;> norm_num
  have e := ht.2
  change |u.price - paid L s - potential (prices thirds) u.y s| ≤ B at e
  have b := (abs_nonneg _).trans e
  have a := projection x i
  change x.gain i - 4/9*u.price = -2/3*(u.y i - Move.unit x.out i + 1/3) at a
  apply abs_le.mpr
  constructor <;> linarith only [a,b,hs,(abs_le.mp m).1,(abs_le.mp m).2,
    (abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp p).1,(abs_le.mp p).2,
    (abs_le.mp (y i)).1,(abs_le.mp (y i)).2]

variable {n k₀ : ℕ} {B a δ : ℝ}

theorem window (p : Route n k₀) (h₀ : 200 ≤ k₀) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    {j : ℕ} (hj : j ≤ p.N) {x : Position} (ht : check thirds p.r B a δ j x)
    (i : Fin 3) :
    |x.gain i - 4/9*paid (n*log 2) (p.u j*log 2)| ≤ radius B * (R (p.k j):ℝ) := by
  have bounds : R (p.k j) ≤ p.u j ∧ p.u j ≤ 4*R (p.k j) := by
    rcases hj.eq_or_lt with rfl | lt
    · rw [p.stop,p.endStage];omega
    exact ⟨(p.base j lt).trans (p.dec lt).le,p.top j lt⟩
  have h := R_lower (h₀.trans (p.low j hj))
  have lo : (R (p.k j):ℝ) ≤ p.u j := by exact_mod_cast bounds.1
  have hi : (p.u j:ℝ) ≤ 4*R (p.k j) := by exact_mod_cast bounds.2
  have hv : p.r j ^ 5 = p.u j * log 2 := root_pow _
  have hs : 1 ≤ p.r j ^ 5 := by
    rw [hv]; linarith [mul_le_mul_of_nonneg_left logtwo.1 (Nat.cast_nonneg (p.u j))]
  have hr : 1 ≤ p.r j := by
    by_contra! lt
    exact (not_lt_of_ge hs) (pow_lt_one₀ (root_nonneg _) lt (by decide))
  have hw : 1 ≤ weight a δ (p.r j) := by
    exact (one_le_pow₀ hr).trans (le_add_of_nonneg_right
      (mul_nonneg hd (extra_bounds ha (by linarith : 0 ≤ p.r j ^ 5)).1))
  have b := deviation hs hw ht i
  rw [show p.r 0 ^ 5 = n*log 2 by unfold Route.r; rw [root_pow,p.start],hv] at b
  apply b.trans
  have e : B+20 ≤ (radius B:ℝ) := Nat.le_ceil _
  have q := (abs_nonneg _).trans ht.2
  linarith only [hi,mul_le_mul_of_nonneg_left logtwo.2 (Nat.cast_nonneg (p.u j)),
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (R (p.k j))),
    mul_le_mul_of_nonneg_left (by linarith only [h] : (1:ℝ) ≤ R (p.k j)) q]

theorem last_window (p : Route n k₀) (h₀ : 200 ≤ k₀) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    {x : Position} (ht : check thirds p.r B a δ p.N x) (i : Fin 3) :
    4/9*paid (n*log 2) (R k₀*log 2) - radius B * (R k₀:ℝ) ≤ x.gain i := by
  have h := (abs_le.mp (window p h₀ ha hd le_rfl ht i)).1
  rw [p.stop,p.endStage] at h
  linarith

end BorderRank.Steering.GoodPath
