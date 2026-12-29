import BorderRank.TripodAtlas
import BorderRank.TripodAssembly

/-!
# Deriving the placement bounds from the general arithmetic tensor geometry inputs

In particular no register inequality and no comparison for a cyclic
shift are assumed. The terms linear in input positions are accounted for
by local bijections of the underlying scalar indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {s : Contact K h}
variable {m l J : ℕ}

theorem affine_sites (p : Copy m → ℝ) (l : ℕ) (a b : ℝ) :
    affine (constDepth m l) (sites p a b) =
      (∑ c, (l:ℝ) * p c) + (m:ℝ)*l*(a+b) := by
  unfold affine
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have eq (k : Fin m) :
      (∑ i : Site, (constDepth m l (k,i):ℝ)*sites p a b (k,i)) =
        (∑ i : Fin 21, (l:ℝ) * p (k,i)) + (l:ℝ)*(a+b) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,sites_zero,
      show (0:Fin 22).succ=(1:Site) from rfl,sites_one]
    simp only [sites_later,constDepth]
    ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem affine_match (h : Arms) (l : ℕ) (p : Equiv.Perm (Pieces m)) (x y : Pieces m → ℝ) :
    (∑ a, l * G (h.X*x a) (h.Y*y (p a)) (h.Z*y (p a))) =
      charge h l p x y + h.q*affine (constDepth m l) x + (1-h.q)*affine (constDepth m l) y := by
  have eq : affine (constDepth m l) y = ∑ a, (l:ℝ)*y (p a) :=
    (Equiv.sum_comp p (fun a => (l:ℝ) * y a)).symm
  rw [eq]
  simp only [affine,constDepth,charge,Fintype.sum_prod_type,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  unfold residual
  ring

theorem position_valid {p : Copy m → ℝ} {a b : ℝ} (hm : 0 < m)
    (v : Inside (sites p a b)) : (0 < a ∧ a ≤ 1) ∧ (0 < b ∧ b ≤ 1) := by
  let i : Fin m := ⟨0,hm⟩
  exact ⟨by simpa only [sites_zero] using v (i,0),by simpa only [sites_one] using v (i,1)⟩

namespace Atlas

variable (A : Atlas s)

theorem match_charge (l : ℕ) (p : Equiv.Perm (Pieces m)) {I : Format}
    (i : I.X) (j : I.Y) (k : I.Z) (x y : Pieces m → ℝ) (hx : Inside x) (hy : Inside y) :
    A.price (matchArray K l p (I:=I) i j k) x y ≤
      charge h l p x y + h.q*affine (constDepth m l) x + (1-h.q)*affine (constDepth m l) y := by
  rw [← affine_match]
  exact A.wires l p (I:=I) i j k x y hx hy

theorem fee_summation (l : ℕ) (p : Fin J → Equiv.Perm (Pieces m))
    (x : Pieces m → ℝ) (b : ℝ) (jp : 0 < J) (hx : Inside x)
    (le : ∀ i j, charge h l ((p i).symm.trans (p j)) x x ≤ b) :
    A.fee l p x ≤ (h.X+h.Y+h.Z)*(2*logb 2 J)+b := by
  let : Nonempty (Fin J) := ⟨⟨0,jp⟩⟩
  let bound := b + affine (constDepth m l) x
  have eb (w : Fin J × Fin J) : A.price (layer K l p w) x x ≤ bound := by
    have c := A.match_charge l ((p w.1).symm.trans (p w.2))
      (I:=(unitTensor K J).shape) w.1 w.2 w.2 x x hx hx
    apply c.trans
    unfold bound
    linarith only [le w.1 w.2]
  have u := A.sum (panel K l p) (fun w => (layer K l p w).val)
    x x bound hx hx (panel_sum K l p) eb
  have lj : logb 2 (Fintype.card (Fin J × Fin J)) = 2*logb 2 J := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,logb_mul (by positivity) (by positivity)]
    ring
  rw [lj] at u
  unfold fee
  unfold bound at u
  linarith only [u]

variable {R : Type} [Fintype R] [DecidableEq R] {d e : R → ℕ} {r : Copy m → R}
variable {I H : Format}

/-- Composition with an arbitrary placed array of input pieces. -/
theorem apply_table {C : Format} (D : Bundle K d) (pull : Pull d e m l r)
    (P : Formula K m l I) (M : Formula K m l H)
    (G : Table K (Pieces m) l)
    (merge : Coeff K G.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C)
    (tip : Tip merge)
    (x : R → ℝ) (E : Ends) (mp : 0 < m)
    (hx : Inside x) (xl : Inside (sites (x ∘ r) E.xp E.xm))
    (yl : Inside (sites (x ∘ r) E.yp E.ym)) :
    A.quote (attach D G (route pull) (fstOut P) (sndOut M) merge) x ≤
      A.quote D x + A.price G (sites (x ∘ r) E.xp E.xm) (sites (x ∘ r) E.yp E.ym) +
      delivery h E ((unitTensor K (2^(m*l))).image P) ((unitTensor K (2^(m*l))).image M) -
      (∑ c, (l:ℝ)* x (r c)) := by
  obtain ⟨⟨xs,xe⟩,⟨xs',xe'⟩⟩ := position_valid mp xl
  obtain ⟨⟨ys,ye⟩,⟨ys',ye'⟩⟩ := position_valid mp yl
  have cost := A.compose D G (route pull) (fstOut P) (sndOut M) merge x _ _ E hx xl yl
    xs xe ys ye xs' xe' ys' ye' tip (local_route pull x _ _) (local_route pull x _ _)
    (local_fst _ _ _) (local_snd _ _ _)
  have up : delivery h E ((unitTensor K (2^(m*l))).image P) ((unitTensor K (2^(m*l))).image M) =
      deliver h I E.xp E.yp + deliver h H E.xm E.ym := rfl
  unfold quote affine
  rw [up,pull.charge_eq x]
  linarith only [cost]

theorem match_cost (D : Bundle K d) (pull : Pull d e m l r)
    (P : Formula K m l I) (M : Formula K m l H)
    (p q : Equiv.Perm (Pieces m)) (x : R → ℝ) (E : Ends) (mp : 0 < m)
    (hx : Inside x) (xl : Inside (sites (x ∘ r) E.xp E.xm))
    (yl : Inside (sites (x ∘ r) E.yp E.ym)) :
    A.quote (mixed D pull P M p q) x ≤ A.quote D x + endsPrice h m l E +
      delivery h E ((unitTensor K (2^(m*l))).image P) ((unitTensor K (2^(m*l))).image M) +
      charge h l (p.symm.trans q) (sites (x ∘ r) E.xp E.xm) (sites (x ∘ r) E.yp E.ym) := by
  rw [mixed_attach]
  apply (A.apply_table D pull P M (bare K l p q) omitUnit tip_omit x E mp hx xl yl).trans
  have wire := A.match_charge l (p.symm.trans q) (I:=(unitTensor K 1).shape) 0 0 0 _ _ xl yl
  rw [affine_sites,affine_sites] at wire
  unfold bare endsPrice
  simp only [Function.comp_apply] at wire
  linarith only [wire]

theorem register_cost (D : Bundle K d) (pull : Pull d e m l r)
    (P : Formula K m l I) (M : Formula K m l H)
    (p : Fin J → Equiv.Perm (Pieces m)) (x : R → ℝ) (a : ℝ)
    (_ : 0 < J) (mp : 0 < m) (hx : Inside x) (xl : Inside (sites (x ∘ r) a a)) :
    A.quote (full D pull P M p) x ≤ A.quote D x + endsPrice h m l (uniform a) +
      delivery h (uniform a) ((unitTensor K (2^(m*l))).image P)
        ((unitTensor K (2^(m*l))).image M) + A.fee l p (sites (x ∘ r) a a) := by
  rw [full_attach]
  apply (A.apply_table D pull P M (panel K l p) times tip_times x (uniform a) mp hx xl xl).trans
  unfold fee endsPrice
  rw [affine_sites]
  dsimp only [Function.comp_apply,uniform]
  exact le_of_eq (by ring)

def placement : Placement s where
  quote := A.quote
  fee := A.fee
  slot := A.quote_slot
  copies := A.quote_copies
  supply := A.quote_supply
  match_cost := by
    intro _ _ _ _ _ _ _ _ D pull _ _ P M
    exact A.match_cost D pull P M
  register_cost := by
    intro _ _ _ _ _ _ _ _ _ D pull _ _ P M
    exact A.register_cost D pull P M
  convex := A.fee_convex
  together := A.fee_together
  summation := A.fee_summation

end Atlas
end BorderRank.Tripod.Cycle

namespace BorderRank.Tripod
universe u
variable {K : Type u} [Field K] {h : Arms}

/-- Theorem 2.1 with only the ambient spectral and exponent inputs. -/
theorem atg_compression [Infinite K] (s : Contact K h) (hw : Exponent K)
    (atg : Cycle.Atlas s) (li : ∀ i, s.Li i)
    (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
    s.system.Escape h.A h.t exponent escapeFactor ∧ s.system.Labels h.A labelFactor :=
  compression s hw atg.placement li hu hv

end BorderRank.Tripod
