import BorderRank.TrackingHits

/-! A finite sequence of targets in order of increasing remaining price.
The index of the short wire is zero. The grid here can be finer than
the eventual packet grid. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering Steering.GoodPath.Shape Finset
open scoped Classical

structure Terrain where
  g : Direction
  c : g.c = 1/12
  k : ℕ
  b : ℕ
  branch : 16 ≤ b
  scale : 10^40*b^2 ≤ k
  cheap : prices g.z 0 * k ≤ 8
  A : Arena
  mesh : 8*A.L ≤ A.r
  large : 128 ≤ A.r
  pos : 0 < A.δ
  error : (A.L:ℝ)*A.r*A.δ ≤ 1
  u : ℝ
  grid : 1/2 ≤ u ∧ u ≤ 1
  ε : ℝ
  slope : 0 < ε ∧ ε ≤ 1
  N : ℕ
  fee : ℕ → ℝ
  width : ℕ → ℝ
  score : ℕ → ℝ
  bounded : ∀ i, score i ∈ Set.Icc (0:ℝ) 1
  clock : ∀ i j : ℕ, i ≤ j → j ≤ N →
    ((j:ℝ)-i)/2 ≤ fee j - fee i ∧ fee j - fee i ≤ 3*((j:ℝ)-i)
  drift : ∀ i j : ℕ, i ≤ j → j ≤ N →
    ε*((j:ℝ)-i) ≤ k*(width i-width j) ∧ k*(width i-width j) ≤ 2*((j:ℝ)-i)

namespace Terrain

variable (s : Terrain)

def price (x : Position) := dot (prices s.g.z) x.gain
def p := prices s.g.z 0
def long (x : Position) := imbalance s.g x.gain
def short (x : Position) := offset s.g x.gain
def center (j : ℕ) (x : Position) := s.short x - s.width j
def due (j n : ℕ) (t : ℝ) := s.fee j + s.p*t - n*log 2
def radius (d : ℕ) := s.b^d * s.k
def start (j l i : ℕ) := j+i*(l*s.k)

def gridNear (l : ℕ) (x : ℝ) : Finset ℤ :=
  Icc ⌈(x-10^12*l)/s.u⌉ ⌊(x+10^12*l)/s.u⌋

def zone (j l : ℕ) (y : Position) := s.gridNear l (s.center j y)

def detects (j l : ℕ) (t : ℤ) (y : Position) :=
  |s.u*t-s.center j y| ≤ 2*10^12*l

def toll (t : ℤ) := s.u*t

structure Safe (d j l n : ℕ) (x : Position) : Prop where
  large : s.k ≤ l
  space : j+l*s.k ≤ s.N
  time : n+32*l^2 ≤ s.A.L
  drift : |s.price x-n*log 2| ≤ d*10^12
  ratio : |s.long x| ≤ 10^9*l
  low : 2*(l:ℝ)^2 ≤ s.due j n (s.center j x)
  high : s.due j n (s.center j x) ≤ 4*(l:ℝ)^2

theorem b16 : (16:ℝ) ≤ s.b := by exact_mod_cast s.branch
theorem bpos : (0:ℝ) < s.b := by linarith [s.b16]
theorem scaleR : 10^40*(s.b:ℝ)^2 ≤ s.k := by exact_mod_cast s.scale
theorem kBig : (10:ℝ)^40 ≤ s.k := by
  linarith only [s.scaleR,one_le_pow₀ (show (1:ℝ) ≤ s.b by linarith [s.b16]) (n:=2)]
theorem kpos : (0:ℝ) < s.k := by linarith [s.kBig]
theorem ppos : 0 ≤ s.p := s.g.price_nonneg _
theorem pSmall : s.p ≤ 1 := by
  apply le_of_mul_le_mul_right _ s.kpos
  change prices s.g.z 0*_ ≤ _
  linarith [s.cheap,s.kBig]
theorem upos : 0 < s.u := by linarith [s.grid.1]
theorem radius_ge (d : ℕ) : s.k ≤ s.radius d :=
  Nat.le_mul_of_pos_left _ (pow_pos (show 0 < s.b by have := s.branch;omega) _)

theorem mem_grid {t : ℤ} {l : ℕ} {x : ℝ} :
    t ∈ s.gridNear l x ↔ |s.toll t - x| ≤ 10^12*l := by
  rw [gridNear,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ s.upos,
    le_div_iff₀ s.upos,toll,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem count {l : ℕ} (x : ℝ) : l ≤ (s.gridNear l x).card := by
  let i := ⌊x/s.u⌋
  have e : Ico i (i+l) ⊆ s.gridNear l x := by
    intro t ht
    obtain ⟨a,b⟩ := mem_Ico.mp ht
    have c : (i:ℝ) ≤ t := by exact_mod_cast a
    have d : (t:ℝ)+1 ≤ (i:ℝ)+l := by exact_mod_cast (show t+1 ≤ i+l by omega)
    have h : (i:ℝ) ≤ x/s.u := Int.floor_le _
    have h' : x/s.u < i+1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ s.upos] at h'
    rw [le_div_iff₀ s.upos] at h
    rw [s.mem_grid,toll,abs_le]
    constructor <;> linarith only [h,h',s.grid.2,
      mul_le_mul_of_nonneg_right c s.upos.le,mul_le_mul_of_nonneg_right d s.upos.le,
      mul_le_mul_of_nonneg_right s.grid.2 (Nat.cast_nonneg l),Nat.cast_nonneg (α:=ℝ) l]
  simpa using card_le_card e

theorem mesh_bounds {m : ℕ} (h : m ≤ s.A.L) :
    8*m ≤ s.A.r ∧ (m:ℝ)*s.A.r*s.A.δ ≤ 1 := by
  refine ⟨(Nat.mul_le_mul_left 8 h).trans s.mesh,?_⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) s.pos.le).trans s.error

end Terrain
end BorderRank.Tracking
