import BorderRank.ExceptionalTimetable
import BorderRank.TripodRectLegs

/-! Uniform mesh and stopping constants for the rectangular ray. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

def maxK (L : ℝ) := 10^23*L^4
def budget (L B₀ : ℝ) := B₀ + 112*L + maxK L
def reserve (L C : ℝ) := (C+20)*L
def width (L B₀ C : ℝ) := C + 100*maxK L*B₀ + 2

structure Frame (g : Direction) (h : Arms) (L w B₀ C d : ℝ) : Prop where
  cap : 1 ≤ L
  speed : 1 ≤ L*w
  low : 1 ≤ L*g.c
  base : 4 ≤ B₀
  bound : 1 ≤ C
  leg : g.z = Walk.z h
  scale : 1 ≤ d
  unit : h.A*d=1
  cheap : h.t ≤ 3*h.A

abbrev Saved (L B₀ C d : ℝ) (J M : ℕ) (H : ℕ → ℝ) (S : Finset ℕ) :=
  Kept (budget L B₀) (reserve L C) d J M H S

namespace Frame
variable (f : Frame g h L w B₀ C d)
include f

theorem pos : 0 < L := zero_lt_one.trans_le f.cap

theorem fast : 0 < w := pos_of_mul_pos_right (zero_lt_one.trans_le f.speed) f.pos.le

theorem max_le : phaseK g.c ≤ maxK L := by
  have h₁ : 1/g.c ≤ L := (div_le_iff₀ g.pos).mpr f.low
  unfold phaseK maxK
  rw [show (1/g.c^2)^2 = (1/g.c)^4 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_pos.mpr g.pos).le h₁ 4) (by norm_num)

theorem max_ge : 1 ≤ maxK L := (phaseK_ge g).trans f.max_le

theorem budget_ge : B₀ ≤ budget L B₀ := by
  unfold budget
  linarith [f.max_ge,f.cap]

theorem reserve_ge : C ≤ reserve L C := by
  unfold reserve
  linarith only [le_mul_of_one_le_right (show 0 ≤ C+20 by linarith [f.bound]) f.cap]

theorem width_ge : 1 ≤ width L B₀ C := by
  unfold width
  linarith only [f.bound,mul_le_mul f.max_ge f.base (by norm_num) (by linarith [f.max_ge])]

theorem cutoff_paid (hm : 1 ≤ M) :
    (C+14)*log M ≤ w*cutoff (reserve L C) M := by
  have hp := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
  have hs : 1 ≤ reserve L C := f.bound.trans f.reserve_ge
  have h₁ := Nat.le_ceil ((reserve L C+20)*(1+log M))
  have h₂ : (C+14)*log M*L ≤ (cutoff (reserve L C) M:ℝ) := by
    change _ ≤ (cutoff (reserve L C) M:ℝ) at h₁
    apply le_trans _ h₁
    unfold reserve
    linarith only [hs,hp,mul_nonneg hp f.pos.le,show 0 ≤ (C+20)*L from
      (mul_nonneg (by linarith [f.bound]) f.pos.le)]
  linarith only [mul_le_mul_of_nonneg_left h₂ f.fast.le,
    mul_le_mul_of_nonneg_left f.speed (show 0 ≤ (C+14)*log M from mul_nonneg (by linarith [f.bound]) hp)]

variable (kpt : Saved L B₀ C d J M H S)
include kpt

theorem start_many : budget L B₀ ≤ M := by
  linarith only [kpt.large, mul_le_mul_of_nonneg_left (one_le_pow₀ f.scale (n:=2))
    (show 0 ≤ budget L B₀ by linarith [kpt.base]),kpt.base]

theorem precise : phaseK g.c ≤ M := by
  apply f.max_le.trans
  apply le_trans _ (f.start_many kpt)
  unfold budget
  linarith [f.cap,f.base]

theorem slots : 112 ≤ (meshSlots M:ℝ)*g.c := by
  have h₁ : 112*L ≤ (M:ℝ) := by
    apply le_trans _ (f.start_many kpt)
    unfold budget
    linarith [f.base,f.max_ge]
  have h₂ : (M:ℝ) ≤ meshSlots M := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := kpt.many; omega)
    unfold meshSlots
    push_cast
    linarith only [le_self_pow₀ hm (show 14 ≠ 0 by decide),hm]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) g.pos.le,f.low]

theorem active : Kept B₀ (reserve L C) d J M H S :=
  ⟨f.base,kpt.bound,kpt.scale,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left f.budget_ge (by norm_num : (0:ℝ) ≤ 100)) (sq_nonneg _)).trans
      kpt.large,kpt.sub,kpt.cut,kpt.costs,kpt.floor,kpt.retained,kpt.localBound⟩

theorem phase_at (v : Stop.Histogram g (meshSlots M)) {b : Triple} (hn : 2 ≤ n)
    (hn' : n ≤ M) (k : ℕ) (hb : total b = 0) (hs : ‖b‖ ≤ g.c) :
    ∃ as, Ready (v.lens (n+k)) (v.lens k) as ∧
      ∀ x, Estimates g.z (phaseK g.c) (duration n) (slack M n) b x (Move.run as x) := by
  rw [Nat.add_comm n k]
  obtain ⟨sc⟩ := v.phase (f.slots kpt) hn k hb hs
  have hm : 1 ≤ M := by omega
  have he : slack M n ≤ 1 := (slack_bound hm hn').trans
    (div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hm)))
  exact ⟨_,sc.ready,sc.estimates hb (hs.trans g.c_le) he (time_bounds hn hn').1⟩

omit kpt in
theorem lens (v : Stop.Histogram g (meshSlots M)) (k : ℕ) (i : Leg) :
    each M k ≤ ⌈L⌉₊ * v.lens k i := by
  have h₁ : (each M k:ℝ)*g.c ≤ v.lens k i := by
    apply le_trans _ (v.enough i k)
    unfold each meshSlots
    push_cast
    linarith only [show 0 ≤ (2:ℝ)^k*M^14*g.c from
      mul_nonneg (by positivity) g.pos.le]
  have h₂ := f.low.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) g.pos.le)
  exact_mod_cast (show (each M k:ℝ) ≤ (⌈L⌉₊:ℝ) * v.lens k i by
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) ⌈L⌉₊),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (each M k))])

end Frame
end BorderRank.Tripod.Capped.Rect
