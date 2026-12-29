import BorderRank.TripodBundle
import BorderRank.TripodRoom

/-!
# Appendix A. The arithmetic tensor geometry inputs on placed tensors

We use the external placement results in their network form. In a
bundle, each unused label coordinate lies at the receiver's current
position. Its affine shared-input charge is included in the quote.
A registered permutation tensor has one output for each piece on each
of the three arms and three registers at the tips. Its fee is its log
price less the affine shared-input charges of these pieces. The fee
therefore inherits joint convexity. Neither price uses the length
schedule or the choices made by the shift construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {R : Type} {m l J : ℕ} {h : Arms}

def Inside {R : Type} (x : R → ℝ) := ∀ i, 0 < x i ∧ x i ≤ 1

/-- Sites for the two additional maps, with Y and Z at equal fractions. -/
structure Ends where
  xp : ℝ
  yp : ℝ
  xm : ℝ
  ym : ℝ

def uniform (s : ℝ) : Ends := ⟨s,s,s,s⟩
def crossed (s g : ℝ) : Ends := ⟨s-g,s,s,s-g⟩

def sites (p : Copy m → ℝ) (a b : ℝ) (k : Pieces m) : ℝ :=
  Fin.cons (α:=fun _ => ℝ) a
    (Fin.cons (α:=fun _ => ℝ) b (fun j => p (k.1,j))) k.2

theorem sites_zero (p : Copy m → ℝ) (a b : ℝ) (k : Fin m) :
    sites p a b (k,0) = a := by simp [sites]
theorem sites_one (p : Copy m → ℝ) (a b : ℝ) (k : Fin m) :
    sites p a b (k,1) = b := by
  change sites p a b (k,(0 : Fin 22).succ) = _
  simp [sites]
theorem sites_later (p : Copy m → ℝ) (a b : ℝ) (k : Fin m) (j : Fin 21) :
    sites p a b (k,j.succ.succ) = p (k,j) := by simp [sites]

def endsPrice (h : Arms) (m l : ℕ) (E : Ends) :=
  m*(l:ℝ) * (h.q*E.xp + (1-h.q)*E.yp + h.q*E.xm + (1-h.q)*E.ym)

def send (h : Arms) (V : Tensor K) (x y : ℝ) :=
  (1-x)*h.X*logX V + (1-y)*(h.Y*logY V+h.Z*logZ V)

def delivery (h : Arms) (E : Ends) (P M : Tensor K) :=
  send h P E.xp E.yp + send h M E.xm E.ym

def legs (h : Arms) (V : Tensor K) := h.X*logX V + h.Y*logY V + h.Z*logZ V

def mixSite {R : Type} (t : ℝ) (x y : R → ℝ) (i : R) := (1-t)*x i + t*y i

/-- External pricing rules. 'quote' includes the linear input costs of
the remaining open labels. 'fee' subtracts all linear input costs on
the permutation tensor, including the two extra receivers. -/
structure Placement (s : Contact K h) where
  quote : ∀ {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ},
    Bundle K d → (R → ℝ) → ℝ
  fee : ∀ {m J : ℕ}, ℕ → (Fin J → Equiv.Perm (Pieces m)) → (Pieces m → ℝ) → ℝ
  /-- Source at a fraction of the tip distances, plus delivery along the remaining arms. -/
  slot : ∀ {L : ℕ} (X V : Tensor K) (f : Maps K (batch (2^L) X).shape V.shape)
      (x : Unit → ℝ), 0 < s.f X → Inside x →
      quote (single X f) x ≤ x () * (L + logb 2 (s.f X)) + (1-x ())*logb 2 (center h V)
  /-- Product of independent placed arrays. -/
  copies : ∀ {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
      {d : R → ℕ} (D : Bundle K d) (x : R × C → ℝ), Inside x →
      quote (replicate D C) x ≤ ∑ a : C, quote D (fun r => x (r,a))
  /-- Inserting the remaining shared labels at their receivers. -/
  supply : ∀ {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ} (D : Bundle K d)
      (x : R → ℝ), Inside x → 0 < s.f (close D) →
      logb 2 (s.f (close D)) ≤ quote D x
  /-- Product and local contraction with the shared labels given by one matching. -/
  match_cost : ∀ {R : Type} [Fintype R] [DecidableEq R] {m l : ℕ}
      {d e : R → ℕ} {r : Copy m → R} (D : Bundle K d) (pull : Pull d e m l r)
      {I H : Format} (P : Formula K m l I) (M : Formula K m l H)
      (p q : Equiv.Perm (Pieces m)) (x : R → ℝ) (E : Ends),
      0 < m → Inside x → Inside (sites (x ∘ r) E.xp E.xm) → Inside (sites (x ∘ r) E.yp E.ym) →
      quote (mixed D pull P M p q) x ≤ quote D x + endsPrice h m l E +
        delivery h E ((unitTensor K (2^(m*l))).image P) ((unitTensor K (2^(m*l))).image M) +
        charge h l (p.symm.trans q) (sites (x ∘ r) E.xp E.xm) (sites (x ∘ r) E.yp E.ym)
  /-- Product and local contraction with a registered permutation tensor. -/
  register_cost : ∀ {R : Type} [Fintype R] [DecidableEq R] {m l J : ℕ}
      {d e : R → ℕ} {r : Copy m → R} (D : Bundle K d) (pull : Pull d e m l r)
      {I H : Format} (P : Formula K m l I) (M : Formula K m l H)
      (p : Fin J → Equiv.Perm (Pieces m)) (x : R → ℝ) (a : ℝ),
      0 < J → 0 < m → Inside x → Inside (sites (x ∘ r) a a) →
      quote (full D pull P M p) x ≤ quote D x + endsPrice h m l (uniform a) +
        delivery h (uniform a) ((unitTensor K (2^(m*l))).image P)
          ((unitTensor K (2^(m*l))).image M) + fee l p (sites (x ∘ r) a a)
  /-- Joint convexity in the placements, ATG Lemma 3.2. -/
  convex : ∀ {m J : ℕ} (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m))
      (x y : Pieces m → ℝ) (a : ℝ), 0 < J → Inside x → Inside y → 0 ≤ a → a ≤ 1 →
      fee l p (mixSite a x y) ≤ (1-a) * fee l p x + a * fee l p y
  /-- Local permutations at three sites, one Y,Z wire and register delivery. -/
  together : ∀ {m J : ℕ} (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m))
      (a : ℝ), 0 < J → 0 < a → a ≤ 1 →
      fee l p (fun _ => a) ≤ (a*(h.Y+h.Z) + (1-a)*(h.X+h.Y+h.Z))*logb 2 J
  /-- ATG (3.2), distributing the summation index once along the entire tripod. -/
  summation : ∀ {m J : ℕ} (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m))
      (x : Pieces m → ℝ) (b : ℝ), 0 < J → Inside x →
      (∀ i j, charge h l ((p i).symm.trans (p j)) x x ≤ b) →
      fee l p x ≤ (h.X+h.Y+h.Z) * (2*logb 2 J) + b

theorem log_center (s : Contact K h) (V : Tensor K) (pos : 0 < s.f V) :
    logb 2 (center h V) = legs h V := by
  have he := pos.trans_le (s.bound V)
  have dims (n : ℕ) (a b w : ℝ) (hw : 0 < w) (hv : 0 < (n:ℝ)^w * a * b) :
      0 < (n:ℝ) := by
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _),Real.zero_rpow hw.ne',zero_mul,zero_mul] at hv
    exact lt_irrefl _ hv
  unfold center at he ⊢
  have x := dims _ _ _ _ h.Xpos he
  have y := dims (Fintype.card V.shape.Y) ((Fintype.card V.shape.X:ℝ)^h.X) ((Fintype.card V.shape.Z:ℝ)^h.Z) _ h.Ypos
    (by rwa [mul_comm _ ((Fintype.card V.shape.X:ℝ)^h.X)])
  have z := dims (Fintype.card V.shape.Z) ((Fintype.card V.shape.X:ℝ)^h.X)
    ((Fintype.card V.shape.Y:ℝ)^h.Y) _ h.Zpos (by rwa [mul_assoc,mul_comm])
  unfold legs logX logY logZ logb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow x,log_rpow y,log_rpow z]
  ring

theorem legs_le {s : Contact K h} (f : Aux s m l) :
    legs h f.plus ≤ m*(l:ℝ) ∧ legs h f.minus ≤ m*(l:ℝ) := by
  have bound (V : Tensor K) (hv : 0 < s.f V) (ce : center h V = s.f V)
      (exact' : Exact V (2^(m*l))) : legs h V ≤ m*(l:ℝ) := by
    obtain ⟨g,hg⟩ := exact'
    have old := s.mono (show unitTensor K (2^(m*l)) ⊵ V from Deg.exactImage g hg)
    rw [s.diag] at old
    rw [← log_center s V hv,ce]
    have le := (Real.logb_le_logb (show (1:ℝ)<2 by norm_num) hv (hv.trans_le old)).mpr old
    have h2 : logb 2 2 = 1 := by simpa only [bits_one] using logb_bits 1
    rw [Nat.cast_pow,Nat.cast_ofNat,logb_pow,h2] at le
    simpa using le
  exact ⟨bound _ f.pp f.cp f.left,bound _ f.pm f.cm f.right⟩

theorem common_cost {s : Contact K h} (f : Aux s m l) {a : ℝ} (ha : a ≤ 1) :
    endsPrice h m l (uniform a) + delivery h (uniform a) f.plus f.minus ≤ 2*m*(l:ℝ) := by
  have e := legs_le f
  unfold legs at e
  unfold endsPrice delivery send uniform
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left e.1 (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left e.2 (sub_nonneg.mpr ha)]

theorem crossed_cost {s : Contact K h} (f : Aux s m l) {a : ℝ} (ha : a ≤ 1)
    (hg : 0 < gamma h l) :
    endsPrice h m l (crossed a (gamma h l)) +
      delivery h (crossed a (gamma h l)) f.plus f.minus ≤ 2*m*(l:ℝ) - 4*m/5 := by
  have old := common_cost f ha
  have d := mul_le_mul_of_nonneg_left f.mixed hg.le
  rw [mul_sub,show gamma h l * (4*m/(5*gamma h l)) = 4*m/5 by field_simp] at d
  unfold endsPrice delivery send crossed uniform at *
  dsimp only at old ⊢
  linarith only [d,old]

theorem fee_bound {s : Contact K h} (z : Placement s) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m)) (hj : (J:ℝ) = bits (m/2))
    {a g : ℝ} (ha : 0.9999 ≤ a) (ha1 : a ≤ 1) (hg : g ≤ 0.0001)
    (scale : (l:ℝ)*h.sigma*g^2 = 1)
    (x : Pieces m → ℝ) (bounds : ∀ i, a-g/2047 ≤ x i ∧ x i ≤ a) :
    z.fee l p x ≤ 0.3795*m := by
  have jp : 0 < J := by exact_mod_cast (show 0 < (J:ℝ) by rw [hj]; exact bits_pos _)
  have jlog : logb 2 J = (m:ℝ)/2 := by rw [hj,logb_bits]
  let y (k : Pieces m) := a + 256*(x k - a)
  have yb (k) : a-256*g/2047 ≤ y k ∧ y k ≤ a := by
    unfold y
    constructor <;> linarith only [bounds k]
  have lo : 0.99 ≤ a-256*g/2047 := by linarith
  have yi : Inside y := by
    intro k
    constructor <;> linarith only [lo,yb k,ha1]
  have e : mixSite (1/256) (fun _ => a) y = x := by funext k; unfold mixSite y; ring
  have cn := z.convex l p (fun _ => a) y (1/256) jp
    (fun _ => ⟨by linarith,ha1⟩) yi (by norm_num) (by norm_num)
  rw [e] at cn
  apply full_bound (Nat.cast_nonneg _) (E₀:=z.fee l p (fun _ => a)) (E₂₅₆:=z.fee l p y)
  · have eq := z.together l p a jp (by linarith) ha1
    rw [jlog] at eq
    linarith only [eq,mul_le_mul_of_nonneg_right (full_at_zero h hu hv ha)
      (Nat.cast_nonneg (α:=ℝ) m)]
  · have eq := z.summation l p y _ jp yi
      (fun i j => full_residual h scale lo ((p i).symm.trans (p j)) y yb)
    rw [jlog] at eq
    linarith only [eq,mul_le_mul_of_nonneg_right h.length_le (Nat.cast_nonneg (α:=ℝ) m)]
  · linarith only [cn]

end BorderRank.Tripod.Cycle
