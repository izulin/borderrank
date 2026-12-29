import BorderRank.TripodCappedSplit
import BorderRank.SteeringRanks

/-! From a finite stopping tree to an actual map. A success leaf uses
scalar supply from the convolution, pays for the selected square and
keeps only the requested wires. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace BorderRank.Tripod.Capped
open Walk Real Finset
universe u
variable {K : Type u} [Field K] {a w b : Size} {o : Leg}

theorem conv_crop (K : Type u) [Field K] {x y m n : ℕ} (a : x ≤ m) (b : y ≤ n) :
    conv K m n ⊵ conv K x y := by
  refine Deg.select (Fin.castLE a) (Fin.castLE b) (Fin.castLE (by omega : x+y-1 ≤ m+n-1)) ?_
  intro i j k
  simp

theorem poly_crop (K : Type u) [Field K] {a' : Size} (le : ∀ i,i ≠ o → a' i ≤ a i) :
    poly K a o ⊵ poly K a' o := by
  rcases leg_cases o with rfl|rfl|rfl
  · exact (conv_crop K (le 1 (by decide)) (le 2 (by decide))).yz.xy
  · exact (conv_crop K (le 0 (by decide)) (le 2 (by decide))).yz
  exact conv_crop K (le 0 (by decide)) (le 1 (by decide))

theorem unit_yz (K : Type u) [Field K] (r : ℕ) :
    Same (unitTensor K r).yz (unitTensor K r) := by
  constructor <;> refine Deg.select id id id ?_ <;> intro i j k <;>
    simp [Tensor.yz,unitTensor] <;> split_ifs <;> grind

theorem unit_yz_xy (K : Type u) [Field K] (r : ℕ) :
    Same (unitTensor K r).yz.xy (unitTensor K r) := by
  constructor <;> refine Deg.select id id id ?_ <;> intro i j k <;>
    simp [Tensor.xy,Tensor.yz,unitTensor] <;> split_ifs <;> grind

variable [Infinite K]

theorem poly_start (K : Type u) [Field K] [Infinite K] (a : Size) (o : Leg)
    {S : ℕ} (len : a 0+a 1+a 2 ≤ S) : unitTensor K S ⊵ poly K a o := by
  have e {i j : Leg} (u : a i+a j-1 ≤ S) : unitTensor K S ⊵ conv K (a i) (a j) :=
    (unitTensor.mono K u).trans
      (ofThin_ranked (ThinMatmul.Border.convolution_rank K (a i) (a j)))
  rcases leg_cases o with rfl|rfl|rfl
  · exact (unit_yz_xy K S).fromDeg.trans (e (i:=1) (j:=2) (by omega)).yz.xy
  · exact (unit_yz K S).fromDeg.trans (e (i:=0) (j:=2) (by omega)).yz
  exact e (i:=0) (j:=1) (by omega)

theorem supply (K : Type u) [Field K] [Infinite K] {r : ℕ}
    (count : ∀ k, k ≠ o → r ≤ a k) : poly K a o ⊵ unitTensor K r := by
  have e (i j : Leg) (hi : i ≠ o) (hj : j ≠ o) : conv K (a i) (a j) ⊵ unitTensor K r :=
    ofThin_deg (Steering.scalar_supply K (count i hi) (count j hj))
  rcases leg_cases o with rfl|rfl|rfl
  · exact (e 1 2 (by decide) (by decide)).yz.xy.trans (unit_yz_xy K r).toDeg
  · exact (e 0 2 (by decide) (by decide)).yz.trans (unit_yz K r).toDeg
  exact e 0 1 (by decide) (by decide)

variable {W V : Tensor K} {m : ℕ → ℕ} {J M : ℕ} {s : Contact K symmetric}

omit [Infinite K] in
theorem product_size (A B : Tensor K) (k : Leg) : size (A.prod B) k = size A k * size B k := by
  rcases leg_cases k with rfl|rfl|rfl
  · exact Fintype.card_prod A.shape.X B.shape.X
  · exact Fintype.card_prod A.shape.Y B.shape.Y
  exact Fintype.card_prod A.shape.Z B.shape.Z

omit [Infinite K] in
theorem square_size (K : Type u) [Field K] (i : ℕ) (k : Leg) : size (square K (2^i)) k = 4^i := by
  have e : 2^i * 2^i = (4:ℕ)^i := by rw [← mul_pow]; norm_num
  rcases leg_cases k with rfl|rfl|rfl <;> change Fintype.card (Fin (2^i) × Fin (2^i)) = 4^i <;> simp [e]

omit [Infinite K] in
theorem wire_size (K : Type u) [Field K] (w : Size) (k : Leg) : size (wire K w) k = dim w k := by
  rcases leg_cases k with rfl|rfl|rfl
  · exact (wire_dim K w).1
  · exact (wire_dim K w).2.1
  exact (wire_dim K w).2.2

theorem terminal (s : Contact K symmetric) (pv : 0 < s.f V) {w' : Size} {i r : ℕ}
    (convert : batch r W ⊵ (square K (2^i)).prod V) (supply' : ∀ k,k ≠ o → r ≤ a k)
    (pw : Positive w') (le : w' ≤ w) (fit : ∀ k,4^i*dim w' k ≤ b k) (pb : Positive b) :
    Walk.cost symmetric (dim w') * exp (rate*i) / Walk.cost symmetric b *
      (s.f V / center symmetric V) ≤
    normalizedPhi s ((node K a w o).prod W) (boxSize b V) := by
  let D := wire K w'
  let E := D.prod ((square K (2^i)).prod V)
  have u : (node K a w o).prod W ⊵ E := by
    have c : node K a w o ⊵ D.prod (unitTensor K r) := (Deg.swap _ _).trans
      ((mm_crop K (le 1) (le 2) (le 0)).prod (supply K supply'))
    exact (c.right W).trans ((Deg.assoc _ _ _).trans (convert.left D))
  have e (k : Leg) : size E k ≤ boxSize b V k := by
    dsimp only [E,D,boxSize]
    rw [product_size,product_size,wire_size,square_size,← Nat.mul_assoc,
      Nat.mul_comm (dim w' k)]
    exact Nat.mul_le_mul_right _ (fit k)
  have v := s.le_phi u (e 0) (e 1) (e 2)
  have pos := pv.trans_le (s.bound _)
  rw [div_mul_div_comm,normalizedPhi,box_price]
  apply div_le_div_of_nonneg_right _ (mul_pos (cost_pos symmetric pb) pos).le
  rw [wire_price s pw]
  simpa only [E,D,s.mul,s.square_price (by positivity : 0 < 2^i),price_dyadic,mul_assoc]
    using v

theorem value (s : Contact K symmetric) (li : ∀ i,s.Li i) (pv : 0 < s.f V)
    (convert : ∀ i ∈ Ico J (J+M), batch (m i) W ⊵ (square K (2^i)).prod V)
    {u : ℝ} (tree : Tree J M m a w o b u) (pb : Positive b) :
    u * (s.f V / center symmetric V) ≤ normalizedPhi s ((node K a w o).prod W) (boxSize b V) := by
  induction tree with
  | miss => rw [zero_mul]; exact normalized_nonneg ..
  | stop mem ready pw le fit => exact terminal s pv (convert _ mem) ready pw le fit pb
  | crop a w _ ih =>
    exact (ih pb).trans (phi_mono s
      (((poly_crop K a).prod (mm_crop K (w 1) (w 2) (w 0))).right W) _)
  | weaken le _ ih =>
    exact (mul_le_mul_of_nonneg_right le (div_pos pv (pv.trans_le (s.bound _))).le).trans (ih pb)
  | @split a w i rev p r t b x y v u ai eq px py _ _ ihx ihy =>
    have sp := switch_pos p
    have lp := sub_pos.mpr (switch_lt p)
    rw [add_mul,mul_assoc,mul_assoc (switch p)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ihx (px.pos lp pb)) lp.le)
      (mul_le_mul_of_nonneg_left (ihy (py.pos sp pb)) sp.le)).trans
      (split_mean s li W w ai eq (part_box px V) (part_box py V))

end BorderRank.Tripod.Capped
