import BorderRank.TripodRectContact

/-! The ideal normalization, geometric prices and batch substitution at rounded dyadic sizes. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w U : ℝ} {J M j r : ℕ}

def sizeAt (a : ℝ) (j : ℕ) := ⌈exp (a*(log 2*j))⌉₊

def atRank (K : Type u) [Field K] (a b c : ℝ) (j r : ℕ) :=
  br (batch r (mm K (sizeAt a j) (sizeAt b j) (sizeAt c j)))

def H (K : Type u) [Field K] (a b c : ℝ) (j r : ℕ) :=
  atRank K a b c j r / ((r:ℝ) * exp (speed a b c*j))

theorem sizeAt_eq (a : ℝ) (j : ℕ) : sizeAt a j = ⌈((2:ℝ)^j)^a⌉₊ := by
  rw [sizeAt,rpow_def_of_pos (by positivity),log_pow]
  congr 2
  ring

theorem ideal_eq (a b c : ℝ) (j : ℕ) : exp (speed a b c*j) = ((2:ℝ)^j)^curve a b c := by
  rw [speed,rpow_def_of_pos (by positivity),log_pow]
  congr 1
  ring

theorem subsize (a : ℝ) (i j : ℕ) : sizeAt a (j+i) ≤ sizeAt a j * sizeAt a i := by
  rw [sizeAt,Nat.cast_add,mul_add,mul_add,exp_add,Nat.ceil_le,Nat.cast_mul]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (exp_pos _).le (Nat.cast_nonneg _)

theorem dyadic_sub (K : Type u) [Field K] (a b c : ℝ) : BatchCost (speed a b c) 1 (H K a b c) := by
  apply normalize_cost (R:=atRank K a b c) le_rfl
  intro i j r hi hj hr
  let m := ⌈((1:ℕ):ℝ)*atRank K a b c i 1 / r⌉₊
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h₁ : (1:ℝ)*atRank K a b c i 1 ≤ (m:ℝ)*r :=
    (div_le_iff₀ hr').mp (by unfold m;simpa using
      (Nat.le_ceil (((1:ℕ):ℝ)*atRank K a b c i 1 / r)))
  have h₂ : 1*atRank K a b c i 1 ≤ m*r := by exact_mod_cast h₁
  rw [atRank,br_one] at h₂
  apply ((mm_crop K (subsize a i j) (subsize b i j) (subsize c i j)).left (unitTensor K 1)).mono.trans
  exact mm_group K _ _ _ _ _ _ _ _ m h₂

theorem AtShape.mm_eq (p : AtShape g h R a b c) (K : Type u) [Field K] (j : ℕ) :
    Stop.product K (rayAt g (speed a b c) j) =
      mm K (sizeAt a j) (sizeAt b j) (sizeAt c j) := by
  rw [p.x_eq]
  simp only [Stop.product,Walk.wire,Walk.roundCap,axes,sizeAt,Pi.smul_apply,smul_eq_mul]
  norm_num [mul_comm]

theorem AtShape.h_eq (p : AtShape g h R a b c) (K : Type u) [Field K] (j : ℕ) :
    H K a b c j 1 = fee K g (speed a b c) j := by
  rw [H,atRank,br_one,fee,p.mm_eq,Nat.cast_one,one_mul]

theorem AtShape.h_ge (p : AtShape g h R a b c) (G : Geometry K) (j : ℕ)
    (hr : 1 ≤ r) : 1 ≤ H K a b c j r := by
  let s := G.point h
  let v := rayAt g (speed a b c) j
  have u := Stop.cost_lower (x:=v) (w:=Walk.roundCap v) h (fun _ => Nat.le_ceil _)
  rw [Walk.wire_price s (Walk.roundCap_pos v),show Stop.rate h v = speed a b c*j from
    ray_price p.arm _] at u
  have e := s.le_br (batch r (Stop.product K v))
  rw [s.copies] at e
  rw [H,atRank,← p.mm_eq,one_le_div (by positivity)]
  exact (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg r)).trans e

theorem AtShape.interval [Infinite K] (p : AtShape g h R a b c) (G : Geometry K)
    (hb : 4 ≤ B₀) (hc : 1 ≤ C) (fill : Fill.{u} (span R) U) (game : Policy B₀ C (speed a b c) U g)
    (J M : ℕ) :
    (∑ j ∈ Ico J (J+M), 1/H K a b c j 1 ^ 2) ≤
      bound (span R) B₀ C * (27*R^2) * ray (surplus a b c) 1 M := by
  simp only [p.h_eq]
  have hl := p.sorted.bound.trans (span_ge p.sorted.bound)
  rw [mul_assoc]
  exact (capped G h g p.arm (h.t_le_three_A p.cheap p.cheap') hl p.sorted.speed_low p.low hb hc fill game J M).trans
    (mul_le_mul_of_nonneg_left (p.compare M) (bound_nonneg _ _ _))

end BorderRank.Tripod.Capped.Rect
