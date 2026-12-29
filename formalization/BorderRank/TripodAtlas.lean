import BorderRank.TripodContract
import BorderRank.TripodPayments

/-!
# External placement rules used by the proof of the lower bound

Each array has a tip format and arbitrarily many further indices on
each arm. The placements of the X indices and of the Y,Z pairs may
vary independently. Log prices are regularized by assigning zero cost
to a zero array. The axioms below do not mention the cyclic construction,
the number of positions in a block, or any choices of scales.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms}

def logPrice (s : Contact K h) (T : Tensor K) := logb 2 (max 1 (s.f T))

theorem price_at_least_one (s : Contact K h) {T : Tensor K} (ht : 0 < s.f T) :
    1 ≤ s.f T := by
  have ne : ∃ i j k, T.val i j k ≠ 0 := by
    by_contra! eq
    have he : T = ⟨T.shape,0⟩ := congrArg (Tensor.mk T.shape) (funext fun i =>
      funext fun j => funext (eq i j))
    exact ht.ne' ((congrArg s.f he).trans (s.zero T.shape))
  obtain ⟨i,j,k,hv⟩ := ne
  have e : T ⊵ unitTensor K 1 := by
    refine Deg.exactImage
      ⟨fun _ a => (T.val i j k)⁻¹ * point i a, fun _ => point j,fun _ => point k⟩ ?_
    funext a b c
    simp only [Maps.act,point_sum,mul_assoc,← mul_sum]
    rw [inv_mul_cancel₀ hv]
    simp [Subsingleton.elim a b,Subsingleton.elim b c]
  simpa only [s.diag,Nat.cast_one] using s.mono e

theorem logPrice_eq (s : Contact K h) {T : Tensor K} (ht : 0 < s.f T) :
    logPrice s T = logb 2 (s.f T) := by rw [logPrice,max_eq_right (price_at_least_one s ht)]

def affine {R : Type} [Fintype R] (d : R → ℕ) (x : R → ℝ) := ∑ i, (d i:ℝ)*x i

def formatPrice (h : Arms) (I : Format) :=
  logb 2 ((Fintype.card I.X:ℝ)^h.X * (Fintype.card I.Y:ℝ)^h.Y * (Fintype.card I.Z:ℝ)^h.Z)

def deliver (h : Arms) (I : Format) (x y : ℝ) :=
  (1-x)*h.X*logb 2 (Fintype.card I.X) +
  (1-y)*(h.Y*logb 2 (Fintype.card I.Y)+h.Z*logb 2 (Fintype.card I.Z))

def Total {R : Type} {d : R → ℕ} {C : Type} [Fintype C] (D : Bundle K d)
    (f : C → Labels d → Labels d → Labels d → Coeff K D.I) :=
  ∀ a b c i j k, D.val a b c i j k = ∑ w, f w a b c i j k

/-- ATG at arbitrarily many sites, stated as external results for
coordinate arrays. 'price' is the base-two log price, with zero cost
for an identically zero array. A local contraction is given by the
explicit coordinate sum in 'attach'. -/
structure RawAtlas (s : Spectrum K) (h : Arms) where
  price : ∀ {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ},
    Bundle K d → (R → ℝ) → (R → ℝ) → ℝ
  /-- Local maps on an ordinary source at distance a, followed by
  delivery of the outputs. The new inputs are left open. -/
  source : ∀ {L : ℕ} (X : Tensor K) {I : Format}
      (f : Maps K (batch (2^L) X).shape I) (x : Unit → ℝ), Inside x →
      price (single X f) x x ≤ x () * logb 2 (max 1 (s.f X)) + (1-x ())*formatPrice h I
  /-- Independent tensor factors at arbitrarily chosen sites. -/
  products : ∀ {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
      {d : R → ℕ} (D : Bundle K d) (x y : R × C → ℝ), Inside x → Inside y →
      price (replicate D C) x y ≤ ∑ a : C, price D (fun r => x (r,a)) (fun r => y (r,a))
  /-- Local contraction with independent shared labels at the same fraction. -/
  close : ∀ {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ} (D : Bundle K d)
      (x : R → ℝ), Inside x → logb 2 (max 1 (s.f (Cycle.close D))) ≤ price D x x + affine d x
  /-- Local operations and delivery. The locations of each map are
  checked on its input coordinates by 'Local' and 'Outlet.At'. -/
  compose : ∀ {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
      {d e : R → ℕ} {g : S → ℕ} (D : Bundle K d) (U : Bundle K g)
      (f : Labels e → Labels g → Labels d) {I H C : Format}
      (P : Outlet K g I) (M : Outlet K g H)
      (merge : Coeff K U.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C)
      (a : R → ℝ) (x y : S → ℝ) (E : Ends), Inside a → Inside x → Inside y →
      0 < E.xp → E.xp ≤ 1 → 0 < E.yp → E.yp ≤ 1 →
      0 < E.xm → E.xm ≤ 1 → 0 < E.ym → E.ym ≤ 1 →
      Tip merge → Local a x f → Local a y f → P.At x y E.xp E.yp → M.At x y E.xm E.ym →
      price (attach D U f P M merge) a a ≤
        price D a a + price U x y + deliver h I E.xp E.yp + deliver h H E.xm E.ym
  /-- Arbitrary product of independent three-site labels, with one pure
  tensor at the tips. Each label is priced by the three-site formula. -/
  wires : ∀ {R : Type} [Fintype R] [DecidableEq R] (l : ℕ) (p : Equiv.Perm R)
      {I : Format} (i : I.X) (j : I.Y) (k : I.Z) (x y : R → ℝ), Inside x → Inside y →
      price (matchArray K l p (I:=I) i j k) x y ≤
        ∑ a, l * G (h.X*x a) (h.Y*y (p a)) (h.Z*y (p a))
  /-- Joint convexity of the log price in the positions (ATG Lemma 3.2). -/
  convex : ∀ {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ} (D : Bundle K d)
      (x y : R → ℝ) (t : ℝ), Inside x → Inside y → 0 ≤ t → t ≤ 1 →
      price D (mixSite t x y) (mixSite t x y) ≤ (1-t) * price D x x + t * price D y y
  /-- Co-located indices can be grouped before delivery of the tip format. -/
  coalesce : ∀ {R : Type} [Fintype R] [DecidableEq R] {l : ℕ} (D : Table K R l)
      (a : ℝ), 0 < a → a ≤ 1 →
      price D (fun _ => a) (fun _ => a) ≤ a*logb 2 (max 1 (s.f (fold D))) + (1-a)*formatPrice h D.I
  /-- ATG (3.2) on an arbitrary finite sum of tensors in the same format. -/
  sum : ∀ {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [Nonempty C]
      {d : R → ℕ} (D : Bundle K d) (f : C → Labels d → Labels d → Labels d → Coeff K D.I)
      (x y : R → ℝ) (b : ℝ), Inside x → Inside y → Total D f →
      (∀ i, price (Bundle.mk D.I (f i)) x y ≤ b) →
      price D x y ≤ (h.X+h.Y+h.Z) * logb 2 (Fintype.card C) + b

/-- The same atlas after recording the center inequality. -/
structure Atlas (s : Contact K h) extends RawAtlas s.toSpectrum h

namespace Atlas

variable {s : Contact K h} (A : Atlas s) {R : Type} [Fintype R] [DecidableEq R]
variable {m l J : ℕ}

def quote {d : R → ℕ} (D : Bundle K d) (x : R → ℝ) := A.price D x x + affine d x
def fee (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m)) (x : Pieces m → ℝ) :=
  A.price (panel K l p) x x - affine (constDepth m l) x

theorem quote_slot {L : ℕ} (X V : Tensor K) (f : Maps K (batch (2^L) X).shape V.shape)
    (x : Unit → ℝ) (fx : 0 < s.f X) (hx : Inside x) :
    A.quote (single X f) x ≤ x () * (L + logb 2 (s.f X)) + (1-x ())*logb 2 (center h V) := by
  have u := A.source X f x hx
  rw [max_eq_right (price_at_least_one s fx)] at u
  unfold formatPrice at u
  unfold quote center
  simp only [affine,Fintype.sum_unique]
  change _ + (L:ℝ) * x () ≤ _
  linarith only [u]

theorem quote_copies {C : Type} [Fintype C] [DecidableEq C]
    {d : R → ℕ} (D : Bundle K d) (x : R × C → ℝ) (hx : Inside x) :
    A.quote (replicate D C) x ≤ ∑ a : C, A.quote D (fun r => x (r,a)) := by
  simp only [quote,affine,Fintype.sum_prod_type,sum_add_distrib]
  rw [sum_comm (f:=fun i : R => fun j : C => (d i:ℝ)*x (i,j))]
  exact add_le_add (A.products D x x hx hx) le_rfl

theorem quote_supply {d : R → ℕ} (D : Bundle K d) (x : R → ℝ) (hx : Inside x)
    (pos : 0 < s.f (Cycle.close D)) : logb 2 (s.f (Cycle.close D)) ≤ A.quote D x := by
  rw [← logPrice_eq s pos]
  exact A.close D x hx

theorem fee_convex (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m))
    (x y : Pieces m → ℝ) (a : ℝ) (_ : 0 < J) (hx : Inside x) (hy : Inside y)
    (lo : 0 ≤ a) (hi : a ≤ 1) :
    A.fee l p (mixSite a x y) ≤ (1-a) * A.fee l p x + a * A.fee l p y := by
  have eq : affine (constDepth m l) (mixSite a x y) =
      (1-a)*affine (constDepth m l) x + a*affine (constDepth m l) y := by
    simp only [affine,mixSite,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold fee
  linarith only [A.convex (panel K l p) x y a hx hy lo hi,eq]

omit [DecidableEq R] in
theorem format_register (p : Fin J → Equiv.Perm R) (l : ℕ) (hj : 0 < J) :
    formatPrice h (panel K l p).I = (h.X+h.Y+h.Z)*logb 2 J := by
  have jp : 0 < (J:ℝ) := by exact_mod_cast hj
  unfold formatPrice
  change logb 2 ((Fintype.card (Fin J):ℝ)^h.X * (Fintype.card (Fin J):ℝ)^h.Y *
    (Fintype.card (Fin J):ℝ)^h.Z) = _
  rw [Fintype.card_fin,← rpow_add jp,← rpow_add jp]
  unfold logb
  rw [log_rpow jp]
  ring

theorem fee_together (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m)) (a : ℝ)
    (hj : 0 < J) (ha : 0 < a) (hi : a ≤ 1) :
    A.fee l p (fun _ => a) ≤ (a*(h.Y+h.Z)+(1-a)*(h.X+h.Y+h.Z))*logb 2 J := by
  have b := A.coalesce (panel K l p) a ha hi
  rw [format_register p l hj] at b
  have f := panel_price s l p hj
  unfold fee
  simp only [affine,constDepth,sum_const,card_univ,nsmul_eq_mul]

  linarith only [b,mul_le_mul_of_nonneg_left f ha.le]

end Atlas
end BorderRank.Tripod.Cycle
