import BorderRank.ExceptionalTangent

/-! # Paying for the missing sides at a successful stop
A single auxiliary wire suffices. At a hit we complete the small
residual by the uniform square-root upper estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering
universe u
variable {K : Type u} [Field K] {h : Arms} {x y q : Triple} {c t B L C U : ℝ}
    {s : Contact K h} {a : Size} {z : Position}

/-- Two rounded products cover their rounded sum. -/
theorem rank_add (K : Type u) [Field K] (x y : Triple) :
    br (product K (x+y)) ≤ br (product K x) * br (product K y) := by
  have le (i) : roundCap (x+y) i ≤ roundCap x i * roundCap y i := by
    apply Nat.ceil_le.mpr
    rw [Pi.add_apply,exp_add,Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (exp_pos _).le (Nat.cast_nonneg _)
  have he := (mm_multiply K (roundCap x 1) (roundCap x 2) (roundCap x 0)
      (roundCap y 1) (roundCap y 2) (roundCap y 0)).trans (mm_crop K (le 1) (le 2) (le 0))
  exact he.mono.trans (br_prod _ _)

def Upper (c C U : ℝ) : Prop := 0 < C ∧ 1 ≤ U ∧ ∀ {F : Type u} [Field F] [Infinite F],
    ∀ x : Triple, Pos x → (∀ i, 3*c ≤ mass x i) → (∀ i, mass x i ≤ 1/2) → 0 < c →
    U ≤ W x → (br (product F x):ℝ) ≤ C*exp (W x)*√(W x)

theorem uniform (c : ℝ) : ∃ C U : ℝ, Upper.{u} c C U := upper c

def fee (C B t : ℝ) := C * exp (24000*B^2) * √(32*t)

theorem fill [Infinite K] (ub : Upper.{u} c C U) (hi : 32*U ≤ t)
    (f : Close h y c t B) :
    (br (product K y):ℝ) ≤ fee C B t * exp (rate h y) := by
  obtain ⟨p,l,u,m,n,e⟩ := f.geometry
  have hu := ub.2.2 (F:=K) _ p m n f.pos (by linarith)
  have cp := ub.1
  exact hu.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) cp.le)
      (sqrt_le_sqrt u) (sqrt_nonneg _) (by positivity)).trans_eq (by rw [exp_add,fee]; ring))

theorem missing [Infinite K] (ub : Upper.{u} c C U) (hi : 32*U ≤ t)
    (f : Close h (y-x) c t B) (hl : 0 ≤ L)
    (cheap : (br (product K x):ℝ) ≤ L*exp (rate h x)) :
    (br (product K y):ℝ) ≤ L * fee C B t * exp (rate h y) := by
  have cost := fill (K:=K) ub hi f
  have hh : (br (product K y):ℝ) ≤ (br (product K x):ℝ)*br (product K (y-x)) := by
    exact_mod_cast (show br (product K y) ≤ _ by simpa using rank_add K x (y-x))
  apply hh.trans
  apply le_trans (mul_le_mul cheap cost (by positivity) (by positivity))
  rw [rate_sub,exp_sub]
  exact le_of_eq (by field_simp)

theorem round_bound (p : ∀ i, 0 ≤ y i) (i : Leg) :
    (dim (roundCap y) i:ℝ) ≤ 4*exp (legs y i) := by
  have u (j) : (roundCap y j:ℝ) ≤ 2*exp (y j) := by
    unfold roundCap
    linarith [Nat.ceil_lt_add_one (exp_pos (y j)).le,one_le_exp_iff.mpr (p j)]
  have t (i j) : (roundCap y i:ℝ)*roundCap y j ≤ 4*(exp (y i)*exp (y j)) :=
    (mul_le_mul (u i) (u j) (by positivity) (by positivity)).trans_eq (by ring)
  rcases leg_cases i with rfl|rfl|rfl <;> norm_num [legs,dim,exp_add] <;> exact t _ _

theorem legs_sub (x y : Triple) (i : Leg) : legs (x-y) i = legs x i - legs y i := by
  rcases leg_cases i with rfl|rfl|rfl <;> norm_num [legs] <;> ring

variable [Infinite K]

theorem pay {ell R v : ℝ} (pv : 1 ≤ v) (pe : 8*v ≤ exp ell)
    (py : ∀ i, 0 ≤ (q-z.gain) i)
    (cost : (br (product K (q-z.gain)):ℝ) ≤ R)
    (supply : ∀ i, i ≠ z.out → 2*v*R ≤ a i) :
    Yield s (cap ell q) q a z v := by
  let m := ⌈v⌉₊
  have pp := zero_lt_one.trans_le pv
  have hm : (m:ℝ) ≤ 2*v := by unfold m;linarith [Nat.ceil_lt_add_one pp.le]
  have ht (i) (ne : i ≠ z.out) : m * br (product K (q-z.gain)) ≤ a i := by
    exact_mod_cast (mul_le_mul hm cost (Nat.cast_nonneg _) (by positivity)).trans (supply _ ne)
  apply Yield.weaken (v:=(m:ℝ)) _ (Nat.le_ceil _)
  refine terminal s (r:=roundCap (q-z.gain)) ht (fun _ => Nat.le_ceil _) ?_
  intro i
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hm (round_bound py i) (Nat.cast_nonneg _) (by positivity)) (exp_pos _).le)
  apply le_trans _ (Nat.le_ceil _)
  rw [legs_sub,exp_sub,cap,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left pe (exp_pos _).le)
  exact le_of_eq (by field_simp;ring)

def excess (h : Arms) (u : ℝ) (z : Position) := rate h z.gain - u

theorem complete {u ell A : ℝ} (ub : Upper.{u} c C U) (hi : 32*U ≤ t)
    (f : Close h (q-z.gain-x) c t B) (hl : 0 ≤ L) (px : Pos x)
    (cheap : (br (product K x):ℝ) ≤ L*exp (rate h x))
    (v : 1 ≤ A*exp (excess h u z)) (pe : 8*(A*exp (excess h u z)) ≤ exp ell)
    (supply : ∀ i, i ≠ z.out → 2*A*L*fee C B t*exp (rate h q-u) ≤ a i) :
    Yield s (cap ell q) q a z (A*exp (excess h u z)) := by
  have pos (i) : 0 ≤ (q-z.gain) i := by
    have p := f.geometry.1 i
    rw [Pi.sub_apply] at p
    linarith [px i]
  apply pay v pe pos (missing ub hi f hl cheap)
  intro i ne
  apply le_trans _ (supply _ ne)
  rw [excess,rate_sub,exp_sub,exp_sub,exp_sub]
  exact le_of_eq (by field_simp)

end BorderRank.Exceptional.Stop
