import BorderRank.Auxiliary

/-!
# Appendix A. The 23-cycle and the radial charges

There is no randomness in the movement rule. For a difference d
of two shifts, the affected ordinary destinations lie in the open
arc from 0 to 1 under repeated addition of d.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset

abbrev Site := Fin 23
abbrev Pieces (m : ℕ) := Fin m × Site
abbrev Row := ℕ → Site

def order (d k : Site) : ℕ := (k.val * (d.val ^ 21 % 23)) % 23
def inside (d k : Site) := decide (0 < order d k ∧ order d k < order d 1)
def xMove (d k : Site) : Bool := (k == 0) || inside d k
def yMove (d k : Site) : Bool := (k == 1) || inside d k

set_option maxHeartbeats 6000000 in
theorem aligned : ∀ d k : Site, d ≠ 0 → xMove d k = yMove d (k+d) := by decide

theorem in_zero (d : Site) : inside d 0 = false := by simp [inside,order]
theorem in_one (d : Site) : inside d 1 = false := by simp [inside]

def loc (s g : ℝ) (a : Bool) := if a then s-g else s

def shiftAt {m : ℕ} (u : Row) : Equiv.Perm (Pieces m) where
  toFun x := (x.1,x.2 + u x.1.val)
  invFun x := (x.1,x.2 - u x.1.val)
  left_inv x := by simp
  right_inv x := by simp

def stepArrow {m : ℕ} (u v : Row) : Equiv.Perm (Pieces m) :=
  (shiftAt u).symm.trans (shiftAt v)

theorem stepArrow_eq {m : ℕ} (u v : Row) (a : Fin m) (k : Site) :
    stepArrow u v (a,k) = (a,k+(v a.val - u a.val)) := by
  simp [stepArrow,shiftAt]
  abel

theorem hit_eq (u v : Site) (k : Site) (ne : u ≠ v) :
    xMove (v-u) k = yMove (v-u) (k+(v-u)) := by
  exact aligned (v-u) _ (sub_ne_zero.mpr ne.symm)

/-- Residual after subtracting the affine price common to all permutations. -/
def residual (h : Arms) (l : ℕ) (x y : ℝ) :=
  l * (G (h.X*x) (h.Y*y) (h.Z*y) - (h.q*x + (1-h.q)*y))

theorem residual_le (h : Arms) {l : ℕ} {g x y b c : ℝ}
    (scale : (l:ℝ)*h.sigma*g^2 = 1)
    (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) (gap : |x-y| ≤ c*g) :
    residual h l x y ≤ c^2 / b := by
  have t := h.tpos
  have h1 := sub_pos.mpr h.tlt
  have lo : b ≤ (1-h.t)*x + h.t*y := by
    linarith only [mul_le_mul_of_nonneg_left hx h1.le,mul_le_mul_of_nonneg_left hy t.le]
  have po := hb.trans_le lo
  unfold residual
  rw [h.radial_code (hb.trans_le hx) (hb.trans_le hy),add_sub_cancel_left,← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg c) hb lo)
  apply div_le_div_of_nonneg_right _ po.le
  have hs := pow_le_pow_left₀ (abs_nonneg _) gap 2
  rw [sq_abs] at hs
  have ss := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) h.sigma_pos.le)
  linarith only [ss,congrArg (fun z => c^2*z) scale]

variable {m J l : ℕ} {s g : ℝ}

def charge (h : Arms) (l : ℕ) (σ : Equiv.Perm (Pieces m)) (x y : Pieces m → ℝ) :=
  ∑ a : Fin m, ∑ k : Site, residual h l (x (a,k)) (y (σ (a,k)))

structure Near (s g : ℝ) (u v : Row) (x y : Pieces m → ℝ) : Prop where
  left : ∀ (a : Fin m) (k : Site),
    let d := v a.val - u a.val
    loc s g (xMove d k) - g/2047 ≤ x (a,k) ∧ x (a,k) ≤ loc s g (xMove d k)
  right : ∀ (a : Fin m) (k : Site),
    let d := v a.val - u a.val
    loc s g (yMove d k) - g/2047 ≤ y (a,k) ∧ y (a,k) ≤ loc s g (yMove d k)
  x0 : ∀ a, x (a,0) = s-g
  y0 : ∀ a, y (a,0) = s
  x1 : ∀ a, x (a,1) = s
  y1 : ∀ a, y (a,1) = s-g

theorem arc_gap {u v : Row} {x y : Pieces m → ℝ} (near : Near s g u v x y)
    (a : Fin m) (k : Site) (aligned' : xMove (v a.val-u a.val) k =
      yMove (v a.val-u a.val) (k+(v a.val-u a.val))) :
    |x (a,k)-y (stepArrow u v (a,k))| ≤ 1/2047 * g := by
  rw [stepArrow_eq, abs_le]
  have X := near.left a k
  have Y := near.right a (k+(v a.val-u a.val))
  dsimp only at X Y
  rw [aligned'] at X
  constructor <;> linarith only [X.1,X.2,Y.1,Y.2]

theorem mixed_residual (h : Arms) (scale : (l:ℝ)*h.sigma*g^2 = 1)
    (hg : 0 ≤ g) (s0 : 0.9999 ≤ s-g-g/2047)
    (w : ℕ → Fin J → Site) (i j : Fin J) {x y : Pieces m → ℝ}
    (near : Near s g (fun a => w a i) (fun a => w a j) x y) :
    charge h l (stepArrow (fun a => w a i) (fun a => w a j)) x y ≤
      (2*agreements m w i j + 23*(m:ℝ)/2047^2)/0.9999 := by
  let u : Row := fun a => w a i
  let v : Row := fun a => w a j
  let σ : Equiv.Perm (Pieces m) := stepArrow u v
  let part (a : Fin m) (k : Site) :=
    (if u a.val = v a.val then (if k=0 then 1 else 0) + (if k=1 then 1 else 0) else 0 : ℝ)
  have estimate (a : Fin m) (k : Site) :
      residual h l (x (a,k)) (y (σ (a,k))) ≤
        (part a k + (1/2047)^2) / 0.9999 := by
    have lo (b : Bool) : 0.9999 ≤ loc s g b - g/2047 := by
      unfold loc
      split <;> linarith only [s0,hg]
    have X := (lo _).trans (near.left a k).1
    have Y := (lo _).trans (near.right (σ (a,k)).1 (σ (a,k)).2).1
    have bd {c : ℝ} := residual_le h (c:=c) scale (by norm_num : (0:ℝ)<0.9999) X Y
    by_cases e : u a.val = v a.val
    · have er : σ (a,k) = (a,k) := by
        unfold σ
        rw [stepArrow_eq,e,sub_self,add_zero]
      by_cases k0 : k=0
      · have le := bd (c:=1) (by
          change |x (a,k) - y (σ (a,k))| ≤ _
          rw [er,k0,near.x0,near.y0,abs_le]; constructor <;> linarith)
        simp only [part,e,k0,ite_true]
        rw [k0] at le
        refine le_trans le ?_
        norm_num
      by_cases k1 : k=1
      · have le := bd (c:=1) (by
          change |x (a,k) - y (σ (a,k))| ≤ _
          rw [er,k1,near.x1,near.y1,abs_le]; constructor <;> linarith)
        simp only [part,e,k1,ite_true]
        rw [k1] at le
        refine le_trans le ?_
        norm_num
      have match' : xMove (v a.val-u a.val) k =
          yMove (v a.val-u a.val) (k+(v a.val-u a.val)) := by
        simp [xMove,yMove,e,beq_eq_false_iff_ne.mpr k0,beq_eq_false_iff_ne.mpr k1]
      have le := bd (c:=1/2047) (arc_gap near a k match')
      simpa [part,e,k0,k1] using le
    · have le := bd (c:=1/2047) (arc_gap near a k (hit_eq _ _ _ e))
      simpa [part,e] using le
  refine le_trans (sum_le_sum (s:=univ) fun a _ =>
    sum_le_sum (s:=univ) fun k _ => estimate a k) ?_
  have inner (a : Fin m) :
      ∑ k : Site, part a k = 2 * (if w a.val i = w a.val j then 1 else 0 : ℝ) := by
    by_cases e : u a.val = v a.val
    · change _ = 2 * (if u a.val = v a.val then 1 else 0 : ℝ)
      simp [part,e,sum_add_distrib]
      norm_num
    · change _ = 2 * (if u a.val = v a.val then 1 else 0 : ℝ)
      simp [part,e]
  unfold agreements
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [← sum_div,sum_add_distrib,inner,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  norm_num [Site]
  exact le_of_eq (by ring)

theorem full_residual (h : Arms) (scale : (l:ℝ)*h.sigma*g^2 = 1)
    (s0 : 0.99 ≤ s-256*g/2047) (σ : Equiv.Perm (Pieces m))
    (x : Pieces m → ℝ) (bound : ∀ p, s-256*g/2047 ≤ x p ∧ x p ≤ s) :
    charge h l σ x x ≤ 23*m*(256/2047)^2/0.99 := by
  have bd (p : Pieces m) :
      residual h l (x p) (x (σ p)) ≤ (256/2047)^2/0.99 := by
    apply residual_le h scale (by norm_num) (s0.trans (bound _).1) (s0.trans (bound _).1)
    rw [abs_le]
    constructor <;> linarith only [bound p,bound (σ p)]
  refine le_trans (sum_le_sum (s:=univ) fun a _ =>
    sum_le_sum (s:=univ) fun k _ => bd (a,k)) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Site]
  exact le_of_eq (by ring)

end BorderRank.Tripod.Cycle
