import BorderRank.SteeringDeliver
import BorderRank.SteeringMartingaleShapeConstants

/-! Uniform support and scale changes in arbitrary directions. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real GoodPath GoodPath.Shape
variable {g : GoodPath.Shape.Direction} {S : Schedule} {n k₀ d : ℕ}
    {B a δ : ℝ} {p : Clock.Route n k₀}

def radius (g : Direction) (B : ℝ) : ℕ := ⌈B+48+12*pBound g.c⌉₊

def margin (g : Direction) (k₀ d : ℕ) (B : ℝ) :=
  (radius g B:ℝ)*Clock.R k₀ + ceiling + log 4 + 30*log (Clock.R k₀) - d

def budget (g : Direction) (B : ℝ) (d : ℕ) :=
  stock (radius g B+8)*(⌊exp d⌋₊*(2*(1+2)))^3

theorem window (p : Clock.Route n k₀) (hk : 200 ≤ k₀) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    {j : ℕ} (hj : j ≤ p.N) {x : Position} (ht : check g.z p.r B a δ j x)
    (i : Fin 3) :
    |x.gain i - side g.z i*Phase.paid (n*log 2) (p.u j*log 2)| ≤
    radius g B * (Clock.R (p.k j):ℝ) := by
  have bounds : Clock.R (p.k j) ≤ p.u j ∧ p.u j ≤ 4*Clock.R (p.k j) := by
    rcases hj.eq_or_lt with rfl | lt
    · rw [p.stop,p.endStage];omega
    exact ⟨(p.base j lt).trans (p.dec lt).le,p.top j lt⟩
  have h := GoodPath.R_lower (hk.trans (p.low j hj))
  have lo : (Clock.R (p.k j):ℝ) ≤ p.u j := by exact_mod_cast bounds.1
  have hi : (p.u j:ℝ) ≤ 4*Clock.R (p.k j) := by exact_mod_cast bounds.2
  have hv : p.r j ^ 5 = p.u j * log 2 := Clock.root_pow _
  have hs : 1 ≤ p.r j ^ 5 := by
    rw [hv]; linarith [mul_le_mul_of_nonneg_left Clock.logtwo.1 (Nat.cast_nonneg (p.u j))]
  have hr : 1 ≤ p.r j := by
    by_contra! lt
    exact (not_lt_of_ge hs) (pow_lt_one₀ (Clock.root_nonneg _) lt (by decide))
  have hw : 1 ≤ Phase.weight a δ (p.r j) := by
    exact (one_le_pow₀ hr).trans (le_add_of_nonneg_right
      (mul_nonneg hd (Phase.extra_bounds ha (by linarith : 0 ≤ p.r j ^ 5)).1))
  have b := g.window hs hw ht i
  rw [show p.r 0 ^ 5 = n*log 2 by unfold Clock.Route.r; rw [Clock.root_pow,p.start],hv] at b
  apply b.trans
  have e : B+48+12*‖prices g.z‖ ≤ (radius g B:ℝ) :=
    (by linarith only [g.price_le] : _ ≤ B+48+12*pBound g.c).trans (Nat.le_ceil _)
  have q := (abs_nonneg _).trans ht.2
  have upper : (p.u j:ℝ)*log 2 ≤ 4*Clock.R (p.k j) := (mul_le_mul_of_nonneg_left Clock.logtwo.2
    (Nat.cast_nonneg (α:=ℝ) (p.u j))).trans (by rw [mul_one]; exact hi)
  linarith only [mul_le_mul_of_nonneg_left upper
    (show (0:ℝ) ≤ 12 + 3*‖prices g.z‖ by positivity),
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (Clock.R (p.k j))),
    mul_le_mul_of_nonneg_right (by linarith only [h] : (1:ℝ) ≤ Clock.R (p.k j)) q]

def plan (b : GoodPath.Shape.Build g p S d B a δ) (hk : 200 ≤ k₀)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) : Blueprint p S d (radius g B) where
  start := b.start
  exit := b.exit
  kernel := b.kernel
  first := b.first
  seed := b.seed
  center j i := side g.z i*Phase.paid (n*log 2) (p.u j*log 2)
  near j hj x hx := window p hk ha hd hj (by rw [← b.accept];exact hx)
  same := b.same
  lengths := b.lengths
  count := b.count
  crop := by
    intro j hj hne H K haux o
    have hm := ((p.next _ hj).resolve_left hne).1
    have hk' := hk.trans (p.low (j+1) hj)
    have tail := b.reset _ hj hne
    have hb := b.narrow (j+1) hj
    rw [← hm] at tail haux
    apply Clock.crop hk' (by rw [hm];exact p.base _ hj) g.z tail.2.2 tail.2.1 _ haux
    intro i
    apply (hb.2 i).trans
    apply le_of_eq
    rw [R_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    norm_num

end BorderRank.Steering.Frame.Shape
