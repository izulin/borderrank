import BorderRank.ExceptionalBridge

/-! # A positive sum of translated heat kernels and its Fisher densities -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Gauss
open Real MeasureTheory Filter Finset
variable {s t c : ℝ} {I : Type} {b : Bool}
    {f g f' g' : Fn}

theorem Partial.add (h : Partial b f f') (e : Partial b g g') :
    Partial b (fun x => f x+g x) (fun x => f' x+g' x) := fun x y =>
  (h x y).add (e x y)

theorem Partial.mul (h : Partial b f f') (e : Partial b g g') :
    Partial b (fun x => f x*g x) (fun x => f' x*g x+f x*g' x) := fun x y =>
  (h x y).mul (e x y)

theorem Partial.const (b : Bool) (a : ℝ) : Partial b (fun _ => a) (fun _ => 0) :=
  fun x _ => hasDerivAt_const x a

theorem Partial.scale (h : Partial b f f') (a : ℝ) :
    Partial b (fun x => a*f x) (fun x => a*f' x) := fun x y => (h x y).const_mul _

theorem Partial.sum (S : Finset I) (f f' : I → Fn)
    (h : ∀ i ∈ S, Partial b (f i) (f' i)) :
    Partial b (fun x => ∑ i ∈ S, f i x) (fun x => ∑ i ∈ S, f' i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Partial.const b 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

structure Mix (I : Type) where
  S : Finset I
  τ : I → ℝ
  m : I → Pt
  e : ℝ
  B : ℝ
  pos : 0 < e
  large : 0 < B
  time : ∀ i ∈ S, 0 < τ i
  axis : ∀ i ∈ S, (m i).2 = 0

def J (f g : Fn) (x : Pt) := g x ^ 2 / f x
def ent (C : ℝ) (f : Fn) (x : Pt) := f x * log (f x/C)

theorem Nice.J (hf : Nice f) (hg : Nice g) (hc : 0 < c) (hp : ∀ x, c ≤ f x) :
    Nice (Gauss.J f g) := by
  unfold Gauss.J
  simp only [div_eq_mul_inv,pow_two]
  exact (hg.times hg).times (hf.inverse hc hp)

theorem Nice.ent (hf : Nice f) (hc : 0 < c) (hp : ∀ x, c ≤ f x) {C : ℝ} (hC : 0 < C) :
    Nice (Gauss.ent C f) := by
  have h : (fun x => Real.log (f x/C)) = fun x => Real.log (f x)-Real.log C := by
    funext x; exact log_div (hc.trans_le (hp x)).ne' hC.ne'
  have n := hf.times ((hf.log hc hp).sub (Nice.const (Real.log C)))
  simp_rw [← show ∀ x, Real.log (f x/C) = Real.log (f x)-Real.log C from fun x => congrFun h x] at n
  exact n

namespace Mix
variable (u : Mix I)

def raw (t : ℝ) (x : Pt) := u.e + ∑ i ∈ u.S, u.B*G (t+u.τ i) (u.m i) x
def slope (t : ℝ) (b : Bool) (x : Pt) := ∑ i ∈ u.S, u.B*G1 b (t+u.τ i) (u.m i) x
def curve (t : ℝ) (b : Bool) (x : Pt) := ∑ i ∈ u.S, u.B*G2 b (t+u.τ i) (u.m i) x
def fish (t : ℝ) (b : Bool) := J (u.raw t) (u.slope t b)
def speed (t : ℝ) (b : Bool) (x : Pt) := u.slope t b x/u.raw t x
def rate (t : ℝ) (x : Pt) := ∑ i ∈ u.S, (u.B/u.τ i)*G (t+u.τ i) (u.m i) x

theorem posT (h : 0 ≤ t) {i : I} (hi : i ∈ u.S) : 0 < t+u.τ i :=
  add_pos_of_nonneg_of_pos h (u.time i hi)
theorem floor (h : 0 ≤ t) (x : Pt) : u.e ≤ u.raw t x :=
  le_add_of_nonneg_right (sum_nonneg (fun _ hi =>
    mul_nonneg u.large.le (G_pos (u.posT h hi) ..).le))
theorem positive (h : 0 ≤ t) (x : Pt) : 0 < u.raw t x := u.pos.trans_le (u.floor h x)
theorem nice (h : 0 ≤ t) : Nice (u.raw t) :=
  (Nice.const _).plus (Nice.sum _ _ fun _ hi =>
    (Nice.const _).times (Nice.gauss (u.posT h hi) _))
theorem nice1 (h : 0 ≤ t) (b : Bool) : Nice (u.slope t b) :=
  Nice.sum _ _ fun _ hi => (Nice.const _).times (Nice.G1 b (u.posT h hi) _)
theorem nice2 (h : 0 ≤ t) (b : Bool) : Nice (u.curve t b) :=
  Nice.sum _ _ fun _ hi => (Nice.const _).times (Nice.G2 b (u.posT h hi) _)
theorem niceJ (h : 0 ≤ t) (b : Bool) : Nice (u.fish t b) :=
  (u.nice h).J (u.nice1 h b) u.pos (u.floor h)
theorem nice_rate (h : 0 ≤ t) : Nice (u.rate t) :=
  Nice.sum _ _ fun _ hi => (Nice.const _).times (Nice.gauss (u.posT h hi) _)

theorem d1 (h : 0 ≤ t) (b : Bool) : Partial b (u.raw t) (u.slope t b) := by
  have d := Partial.sum u.S (fun i x => u.B*G (t+u.τ i) (u.m i) x)
    (fun i x => u.B*G1 b (t+u.τ i) (u.m i) x)
    (fun _ hi => (G_deriv b (u.posT h hi) _).scale _)
  simpa only [zero_add] using! (Partial.const b u.e).add d

theorem d2 (h : 0 ≤ t) (b : Bool) : Partial b (u.slope t b) (u.curve t b) :=
  Partial.sum u.S (fun i x => u.B*G1 b (t+u.τ i) (u.m i) x)
    (fun i x => u.B*G2 b (t+u.τ i) (u.m i) x)
    (fun _ hi => (G1_deriv b (u.posT h hi) _).scale _)

theorem smooth (hs : 0 < s) (ht : 0 ≤ t) (p : Pt) :
    H s p (u.raw t) = u.raw (s+t) p := by
  let v (i : I) (x : Pt) := u.B*G (t+u.τ i) (u.m i) x
  have hn : ∀ i ∈ u.S, Nice (v i) :=
    fun _ hi => (Nice.const _).times (Nice.gauss (u.posT ht hi) _)
  unfold raw
  rw [H_add hs p (Nice.const _) (Nice.sum _ _ hn),H_const hs,H_sum hs p _ _ hn]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [H_smul,H_G hs (u.posT ht hi),add_assoc,G_symm]

theorem smooth1 (hs : 0 < s) (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    H s p (u.slope t b) = u.slope (s+t) b p := by
  unfold slope
  rw [H_sum hs p _ (fun i x => u.B*G1 b (t+u.τ i) (u.m i) x)
    (fun i hi => (Nice.const _).times (Nice.G1 b (u.posT ht hi) _))]
  apply sum_congr rfl
  intro i hi
  rw [H_smul,H_G1 b hs (u.posT ht hi),add_assoc]

theorem smooth2 (hs : 0 < s) (ht : 0 ≤ t) (b : Bool) (p : Pt) :
    H s p (u.curve t b) = u.curve (s+t) b p := by
  unfold curve
  rw [H_sum hs p _ (fun i x => u.B*G2 b (t+u.τ i) (u.m i) x)
    (fun i hi => (Nice.const _).times (Nice.G2 b (u.posT ht hi) _))]
  apply sum_congr rfl
  intro i hi
  rw [H_smul,H_G2 b hs (u.posT ht hi),add_assoc]

theorem smooth_rate (hs : 0 < s) (ht : 0 ≤ t) (p : Pt) :
    H s p (u.rate t) = u.rate (s+t) p := by
  unfold rate
  rw [H_sum hs p _ (fun i x => (u.B/u.τ i)*G (t+u.τ i) (u.m i) x)
    (fun i hi => (Nice.const _).times (Nice.gauss (u.posT ht hi) _))]
  apply sum_congr rfl
  intro i hi
  rw [H_smul,H_G hs (u.posT ht hi),add_assoc,G_symm]

end Mix
end BorderRank.Exceptional.Gauss
