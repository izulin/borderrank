import BorderRank.TripodWires
import BorderRank.Joint

/-! # Appendix B. A split in any orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Walk
open ThinMatmul.Border (root binary)
universe u
variable {K : Type u} [Field K]

def order (i : Leg) (rev : Bool) (A : Tensor K) : Tensor K :=
  let T := if rev then A.yz else A
  if i=0 then T else if i=1 then T.yz.xy else T.xy.yz

def ahead (i : Leg) (rev : Bool) : Leg :=
  if i=0 then (if rev then 2 else 1)
  else if i=1 then (if rev then 0 else 2) else (if rev then 1 else 0)

theorem permutation (j o : Leg) (hne : o ≠ j) :
    ∃ i rev, j = ahead i rev ∧ o = ahead i (!rev) := by
  rcases leg_cases j with rfl|rfl|rfl <;> rcases leg_cases o with rfl|rfl|rfl <;>
    first | exact False.elim (hne rfl) | decide

theorem different (i : Leg) (rev : Bool) :
    i ≠ ahead i rev ∧ i ≠ ahead i (!rev) ∧ ahead i rev ≠ ahead i (!rev) := by
  rcases leg_cases i with rfl|rfl|rfl <;> cases rev <;> decide

theorem cover (i k : Leg) (rev : Bool) :
    k = i ∨ k = ahead i rev ∨ k = ahead i (!rev) := by
  rcases leg_cases i with rfl|rfl|rfl <;> rcases leg_cases k with rfl|rfl|rfl <;>
    cases rev <;> decide

theorem Same.ordering {A B : Tensor K} (x : Same A B) (i : Leg) (rev : Bool) :
    Same (order i rev A) (order i rev B) := by
  unfold order
  dsimp only
  split_ifs <;> first | exact x | exact x.yz | exact x.yz.xy | exact x.xy.yz | exact x.xy | exact x.yz.xy.yz

theorem order_prod (i : Leg) (rev : Bool) (A B : Tensor K) :
    order i rev (A.prod B) = (order i rev A).prod (order i rev B) := by
  unfold order
  dsimp only
  split_ifs <;> rfl

omit [Field K] in
theorem order_rev (i : Leg) (rev : Bool) (A : Tensor K) :
    order i rev A.yz = order i (!rev) A := by cases rev <;> rfl

variable (K : Type u) [Field K]

def poly (a : Size) (o : Leg) : Tensor K :=
  if o = 0 then (conv K (a 1) (a 2)).yz.xy
  else if o = 1 then (conv K (a 0) (a 2)).yz
  else conv K (a 0) (a 1)

def wire (w : Size) : Tensor K := mm K (w 1) (w 2) (w 0)
def node (a w : Size) (o : Leg) := (poly K a o).prod (wire K w)

theorem order_poly (a : Size) (i : Leg) (rev : Bool) :
    Same (order i rev (conv K (a i) (a (ahead i rev)))) (poly K a (ahead i (!rev))) := by
  rcases leg_cases i with rfl|rfl|rfl <;> cases rev
  · exact Same.refl _
  · exact Same.refl _
  · exact Same.refl _
  · exact conv_xy K (a 1) (a 0)
  · exact (conv_xy K (a 2) (a 0)).yz
  · exact (conv_xy K (a 2) (a 1)).yz.xy

theorem order_wire (w : Size) (i : Leg) (rev : Bool) :
    Same (order i rev (mm K (w (ahead i rev)) (w (ahead i (!rev))) (w i))) (wire K w) := by
  rcases leg_cases i with rfl|rfl|rfl <;> cases rev
  · exact Same.refl _
  · exact mm_yz K (w 2) (w 1) (w 0)
  · exact (mm_yz K (w 2) (w 0) (w 1)).xy.trans (mm_xy K _ _ _)
  · exact mm_xy K (w 0) (w 2) (w 1)
  · exact (mm_xy K (w 0) (w 1) (w 2)).yz.trans (mm_yz K _ _ _)
  · exact (mm_yz K (w 1) (w 0) (w 2)).xy.yz.trans
      ((mm_xy K _ _ _).yz.trans (mm_yz K _ _ _))

theorem root_node (a w : Size) (i : Leg) (rev : Bool) (p r e f g : ℕ)
    (ai : a i = r+1) (wi : w i = p*g)
    (wj : w (ahead i rev) = e) (wo : w (ahead i (!rev)) = f) :
    Same (orient i rev ((root K p r (a (ahead i rev))).prod (thinWire K e f g)))
      (node K a w (ahead i (!rev))) := by
  have eq := (root_prod K p r (a (ahead i rev)) e f g).ordering i rev
  rw [order_prod,← ai,← wi,← wj,← wo] at eq
  subst e; subst f
  exact eq.trans ((order_poly K a i rev).prod (order_wire K w i rev))

theorem mirror_node (a w : Size) (i : Leg) (rev : Bool) (r : ℕ) (ai : a i = r+1) :
    Same (orient i rev ((root K 1 r (a (ahead i (!rev)))).mirror.prod
        (thinWire K (w (ahead i rev)) (w (ahead i (!rev))) (w i))))
      (node K a w (ahead i rev)) := by
  have eq := (root_mirror_prod K r (a (ahead i (!rev))) (w (ahead i rev))
    (w (ahead i (!rev))) (w i)).ordering i rev
  rw [order_prod,order_rev,← ai] at eq
  have p := order_poly K a i (!rev)
  rw [Bool.not_not] at p
  exact eq.trans (p.prod (order_wire K w i rev))

theorem poly_output (a b : Size) (o : Leg) (eq : ∀ k, k ≠ o → a k = b k) :
    poly K a o = poly K b o := by
  rcases leg_cases o with rfl|rfl|rfl
  · norm_num [poly,eq 1 (by decide),eq 2 (by decide)]
  · norm_num [poly,eq 0 (by decide),eq 2 (by decide)]
  · norm_num [poly,eq 0 (by decide),eq 1 (by decide)]

/-- Construct the initial lengths by walking backwards from (1,1,1). -/
def lengths : List Leg → Size
  | [], _ => 1
  | j :: l, k => lengths l k + if k=j then 1 else 0

theorem len_pos (l : List Leg) : Positive (lengths l) := by
  intro i
  induction l with
  | nil => simp [lengths]
  | cons j l ih => rw [lengths]; exact Nat.add_pos_left ih _

theorem len_sum (l : List Leg) :
    lengths l 0 + lengths l 1 + lengths l 2 = l.length + 3 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rcases leg_cases j with rfl|rfl|rfl <;> norm_num [lengths] <;> omega

theorem len_local (l : List Leg) (i : Leg) (rev : Bool) :
    lengths l (ahead i rev) + lengths l (ahead i (!rev)) + lengths l i = l.length + 3 := by
  have h := len_sum l
  rcases leg_cases i with rfl|rfl|rfl <;> cases rev <;> norm_num [ahead] <;> omega

def change (w : Size) (i : Leg) (d : ℕ) : Size := fun k => if k = i then d else w k

variable {K : Type u} [Field K] [Infinite K] {h : Arms}

theorem binary_mean (s : Contact K h) (li : ∀ i, s.Li i)
    (i : Leg) (rev : Bool) (l : List Leg) (w : Size)
    {b x y : Size} (p : Part i (1-theta l.length) b x) (q : Part i (theta l.length) b y) :
    (1-theta l.length)*normalizedPhi s
      (node K (lengths l) (change w i ((l.length+3)*w i)) (ahead i (!rev))) x +
    theta l.length*normalizedPhi s (node K (lengths l) w (ahead i rev)) y ≤
    normalizedPhi s (node K (lengths (ahead i rev :: l))
      (change w i ((l.length+2)*w i)) (ahead i (!rev))) b := by
  let r := lengths l i - 1
  have ai : lengths l i = r + 1 := (Nat.sub_add_cancel (len_pos l i)).symm
  have hd := different i rev
  have ai' : lengths (ahead i rev :: l) i = r + 1 := by simp [lengths,hd.1,ai]
  have eq : (l.length+1+1)*1 = lengths l (ahead i rev) + lengths l (ahead i (!rev)) + r := by
    have e := len_local l i rev
    omega
  let t := triProd (binary K eq) (thinWire K (w (ahead i rev)) (w (ahead i (!rev))) (w i))
  have split := joint_tri i rev t p.shared q.shared (private_sum p q)
  have mean := phi_mean s (li i) (theta_pos l.length)
    (by linarith [theta_le l.length]) p q split
  have left := root_node K (lengths l) (change w i ((l.length+3)*w i)) i rev (l.length+3) r
    (w (ahead i rev)) (w (ahead i (!rev))) (w i) ai (by simp [change])
    (by simp [change,Ne.symm hd.1]) (by simp [change,Ne.symm hd.2.1])
  have high := mirror_node K (lengths l) w i rev r ai
  have low := root_node K (lengths (ahead i rev :: l)) (change w i ((l.length+2)*w i)) i rev
    (l.length+2) r (w (ahead i rev)) (w (ahead i (!rev))) (w i) ai' (by simp [change])
    (by simp [change,Ne.symm hd.1]) (by simp [change,Ne.symm hd.2.1])
  rw [show lengths (ahead i rev :: l) (ahead i rev) = lengths l (ahead i rev) + 1 by
    simp [lengths]] at low
  rw [← left.phi s x,← high.phi s y,← low.phi s b]
  exact mean

end BorderRank.Tripod.Walk
