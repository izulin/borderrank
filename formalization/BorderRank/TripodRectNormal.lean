import BorderRank.TripodRectUncap

/-! Comparison of the rounded and ideal normalizers via the contact inequalities. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional Filter
open Shape (Direction)
open scoped Classical Topology
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {g : Direction} {h : Arms}
  {a b c L B₀ C D R w : ℝ} {J M j r : ℕ}

def price (x y z : ℝ) : ℝ :=
  if y*z < x*(y+z) ∧ x*z < y*(x+z) ∧ x*y < z*(x+y) then curve x y z
  else max (x+y) (max (y+z) (z+x))

def rounded (a b c : ℝ) (j : ℕ) :=
  price (log (sizeAt a j)) (log (sizeAt b j)) (log (sizeAt c j))

def normalized (K : Type u) [Field K] (a b c : ℝ) (j r : ℕ) :=
  atRank K a b c j r / ((r:ℝ)*exp (rounded a b c j))

theorem price_sorted (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ca : c ≤ a) (cb : c ≤ b) :
    price a b c = if a*b < c*(a+b) then curve a b c else a+b := by
  have h₁ : b*c < a*(b+c) := by
    linarith only [mul_le_mul_of_nonneg_left ca pb.le,mul_pos pa pc]
  have h₂ : a*c < b*(a+c) := by
    linarith only [mul_le_mul_of_nonneg_left cb pa.le,mul_pos pb pc]
  simp only [price,h₁,h₂,true_and,
    max_eq_left (max_le (by linarith : b+c ≤ a+b) (by linarith : c+a ≤ a+b))]

theorem sizeAt_mono (h : a ≤ b) (j : ℕ) : sizeAt a j ≤ sizeAt b j := by
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (by linarith [half_lower]) (by positivity))

theorem log_size (pa : 0 < a) (hj : 1 ≤ j) :
    0 < log (sizeAt a j) ∧ a*(log 2*j) ≤ log (sizeAt a j) ∧
      log (sizeAt a j) ≤ a*(log 2*j)+1 := by
  have hu : 0 < log 2 := by linarith [half_lower]
  have h₁ : 0 < (sizeAt a j:ℝ) := lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)
  have h₂ : a*(log 2*j) ≤ log (sizeAt a j) := by
    rw [← exp_le_exp,exp_log h₁]
    exact Nat.le_ceil _
  refine ⟨lt_of_lt_of_le (by positivity) h₂,h₂,?_⟩
  rw [← exp_le_exp,exp_log h₁]
  exact ceil_exp (by positivity)

theorem log_size_mono (h : a ≤ b) (j : ℕ) :
    log (sizeAt a j) ≤ log (sizeAt b j) :=
  log_le_log (lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)) (Nat.cast_le.mpr (sizeAt_mono h j))

theorem Sorted.rounded_eq (p : Sorted R a b c) (hj : 1 ≤ j) :
    rounded a b c j = logPrice (sizeAt a j) (sizeAt b j) (sizeAt c j) := by
  rw [rounded,price_sorted (log_size p.pos.1 hj).1 (log_size p.pos.2.1 hj).1
    (log_size p.pos.2.2 hj).1 (log_size_mono p.left _) (log_size_mono p.right _),
    logPrice,show curve (log (sizeAt c j)) (log (sizeAt a j)) (log (sizeAt b j)) =
      curve (log (sizeAt a j)) (log (sizeAt b j)) (log (sizeAt c j)) by unfold curve;ring]

theorem tangent_sorted (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ca : c ≤ a) (cb : c ≤ b) (h : Arms) :
    h.X*(a+b)+h.Y*(b+c)+h.Z*(c+a) ≤ price a b c := by
  rw [price_sorted pa pb pc ca cb]
  split
  · exact tangent_axes pa pb pc h
  next h₁ =>
    let z := a*b/(a+b)
    have hz : 0 < z := by unfold z;positivity
    have uz : c ≤ z := (le_div_iff₀ (by positivity)).mpr (not_lt.mp h₁)
    have he : curve a b z = a+b := by
      unfold z curve
      field_simp
      ring
    have u := tangent_axes pa pb hz h
    rw [he] at u
    linarith only [u,mul_le_mul_of_nonneg_left uz h.Ypos.le,mul_le_mul_of_nonneg_left uz h.Zpos.le]

theorem Sorted.rounding (p : Sorted R a b c) (hj : 1 ≤ j) :
    speed a b c*j ≤ rounded a b c j ∧ rounded a b c j ≤ speed a b c*j+3 := by
  let t := log 2 * j
  let A := log (sizeAt a j)
  let B := log (sizeAt b j)
  let D := log (sizeAt c j)
  have pt : 0 < t := mul_pos (by linarith [half_lower]) (by positivity)
  obtain ⟨pA,lA,uA⟩ := log_size p.pos.1 hj
  obtain ⟨pB,lB,uB⟩ := log_size p.pos.2.1 hj
  obtain ⟨pD,lD,uD⟩ := log_size p.pos.2.2 hj
  have hl := log_size_mono p.left j
  have hr := log_size_mono p.right j
  rw [speed,mul_assoc,rounded]
  constructor
  · obtain ⟨h,_,e⟩ := axes_contact p.interior
    have ht := tangent_sorted pA pB pD hl hr h
    linarith only [ht,congrArg (fun x => x*(log 2*j)) e,
      mul_le_mul_of_nonneg_left (add_le_add lA lB) h.Xpos.le,
      mul_le_mul_of_nonneg_left (add_le_add lB lD) h.Ypos.le,
      mul_le_mul_of_nonneg_left (add_le_add lD lA) h.Zpos.le]
  rw [price_sorted pA pB pD hl hr]
  split
  next st =>
    have he₁ : B*D < A*(B+D) := by
      unfold A B D
      linarith only [mul_pos pA pD,mul_le_mul_of_nonneg_left hl pB.le]
    have he₂ : A*D < B*(A+D) := by
      unfold A B D
      linarith only [mul_pos pB pD,mul_le_mul_of_nonneg_left hr pA.le]
    obtain ⟨h,_,e⟩ := axes_contact (a:=A) (b:=B) (c:=D) ⟨pA,pB,pD,he₁,he₂,st⟩
    unfold A B D at e
    have hh := mul_le_mul_of_nonneg_right (tangent_axes p.pos.1 p.pos.2.1 p.pos.2.2 h) pt.le
    unfold t at hh
    linarith only [e,hh,h.length_le,
      mul_le_mul_of_nonneg_left (add_le_add uA uB) h.Xpos.le,
      mul_le_mul_of_nonneg_left (add_le_add uB uD) h.Ypos.le,
      mul_le_mul_of_nonneg_left (add_le_add uD uA) h.Zpos.le]
  have hh := mul_le_mul_of_nonneg_right (coarse_price p.pos.1 p.pos.2.1 p.pos.2.2) pt.le
  unfold t at hh
  linarith only [uA,uB,hh]

end BorderRank.Tripod.Capped.Rect
