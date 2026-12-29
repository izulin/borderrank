import BorderRank.TripodFactors

/-! A split in the presence of an arbitrary auxiliary tensor. The
polynomial decrements and denominator of the input wire are independent.
The change in the output box is accounted for before applying Li. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tripod.Capped
open Walk Real
universe u
variable {K : Type u} [Field K] {h : Arms} {b x y a w : Size}

def size (T : Tensor K) : Size := fun i =>
  if i=0 then Fintype.card T.shape.X else if i=1 then Fintype.card T.shape.Y
  else Fintype.card T.shape.Z

def boxSize (b : Size) (V : Tensor K) : Size := fun i => b i * size V i

omit [Field K] in
theorem box_price (h : Arms) (V : Tensor K) (b : Size) :
    Walk.cost h (boxSize b V) = Walk.cost h b * center h V := by
  unfold boxSize Walk.cost size center
  norm_num [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

omit [Field K] in
theorem part_box {i : Leg} {p : ℝ} (d : Part i p b x) (V : Tensor K) :
    Part i p (boxSize b V) (boxSize x V) := by
  refine ⟨by simp [boxSize,d.shared],fun k ne => ?_⟩
  rw [boxSize,boxSize,Nat.cast_mul,Nat.cast_mul,d.other k ne,mul_assoc]

def thin (W : Tensor K) : ThinMatmul.Border.Tensor K where
  L := W.shape.X
  M := W.shape.Y
  R := W.shape.Z
  val := W.val

def undo (i : Leg) (rev : Bool) (W : Tensor K) : ThinMatmul.Border.Tensor K :=
  let T := if i=0 then W else if i=1 then W.xy.yz else W.yz.xy
  thin (if rev then T.yz else T)

theorem orient_prod (i : Leg) (rev : Bool) (W : Tensor K) (D : ThinMatmul.Border.Tensor K) :
    orient i rev (D.prod (undo i rev W)) = (orient i rev D).prod W := by
  rcases leg_cases i with rfl|rfl|rfl <;> cases rev <;> rfl

/-- A triangular decomposition survives arbitrary auxiliary factors even
when the held leg is changed. -/
theorem lift_mean [Infinite K] (s : Contact K h) (li : ∀ i,s.Li i)
    (W : Tensor K) (i : Leg) (rev : Bool) {D A B : ThinMatmul.Border.Tensor K}
    (d : ThinMatmul.Border.Tri D A B)
    {u : ℝ} (pu : 0 < u) (lu : u < 1)
    (px : Part i (1-u) b x) (py : Part i u b y) :
    (1-u)*normalizedPhi s ((orient i rev A).prod W) x +
    u*normalizedPhi s ((orient i rev B).prod W) y ≤
    normalizedPhi s ((orient i rev D).prod W) b := by
  have split := joint_tri i rev (triProd d (undo i rev W)) px.shared py.shared
    (private_sum px py)
  rw [orient_prod,orient_prod,orient_prod] at split
  exact phi_mean s (li i) pu lu px py split

theorem switch_pos (p : ℕ) : 0 < switch p := by unfold switch; positivity
theorem switch_lt (p : ℕ) : switch p < 1 := by
  apply (div_lt_one (by positivity : 0 < (p:ℝ)+2)).mpr
  linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem split_mean [Infinite K] (s : Contact K h) (li : ∀ i,s.Li i)
    (W : Tensor K) (w : Size) {i : Leg} {rev : Bool} {p r t : ℕ}
    (ai : a i = t+1) (eq : (p+1)*r = a (ahead i rev) + a (ahead i (!rev)) + t)
    (px : Part i (1-switch p) b x) (py : Part i (switch p) b y) :
    (1-switch p)*normalizedPhi s
      ((node K a (change w i ((p+2)*w i)) (ahead i (!rev))).prod W) x +
    switch p*normalizedPhi s ((node K a w (ahead i rev)).prod W) y ≤
    normalizedPhi s ((node K (change a (ahead i rev) (a (ahead i rev)+r))
      (change w i ((p+1)*w i)) (ahead i (!rev))).prod W) b := by
  let U := thinWire K (w (ahead i rev)) (w (ahead i (!rev))) (w i)
  have d := lift_mean s li W i rev (triProd (ThinMatmul.Border.binary K eq) U)
    (switch_pos p) (switch_lt p) px py
  have hd := different i rev
  have l := root_node K a (change w i ((p+2)*w i)) i rev (p+2) t
    (w (ahead i rev)) (w (ahead i (!rev))) (w i) ai (by simp [change])
    (by simp [change,Ne.symm hd.1]) (by simp [change,Ne.symm hd.2.1])
  have g := mirror_node K a w i rev t ai
  have u := root_node K (change a (ahead i rev) (a (ahead i rev)+r))
    (change w i ((p+1)*w i)) i rev (p+1) t
    (w (ahead i rev)) (w (ahead i (!rev))) (w i)
    (by simp [change,hd.1,ai]) (by simp [change])
    (by simp [change,Ne.symm hd.1]) (by simp [change,Ne.symm hd.2.1])
  rw [show change a (ahead i rev) (a (ahead i rev)+r) (ahead i rev) =
    a (ahead i rev)+r by simp [change]] at u
  rw [← (l.prod (Same.refl W)).phi s x,← (g.prod (Same.refl W)).phi s y,
    ← (u.prod (Same.refl W)).phi s b]
  exact d

end BorderRank.Tripod.Capped
