import BorderRank.TripodExponent

/-! # Closed spectral sublevel sets

The semiring and linear-restriction laws imply Zariski closedness.
Interpolate each tensor power simultaneously on all its coordinates,
then absorb the polynomial cost using multiplicativity. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace BorderRank
open Real Tripod Tripod.Interpolation Finset Filter
universe u

/-- Affine spectral laws, without a topology assumption. -/
structure PreSpectrum (K : Type u) [Field K] where
  f : Tensor K → ℝ
  nonneg : ∀ X, 0 ≤ f X
  diag : ∀ r, f (unitTensor K r) = r
  sum : ∀ X Y, f (X.sum Y) = f X + f Y
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  restrict : ∀ (A : Tensor K) {I} (m : Maps K A.shape I), f ⟨I,m.act A.val⟩ ≤ f A

namespace PreSpectrum
variable {K : Type u} [Field K] {I : Format} (s : PreSpectrum K) {A B : Tensor K}

theorem image (m : Maps K A.shape B.shape) (eq : m.act A.val = B.val) :
    s.f B ≤ s.f A := by simpa only [eq] using s.restrict A m

theorem select (x : B.shape.X → A.shape.X) (y : B.shape.Y → A.shape.Y)
    (z : B.shape.Z → A.shape.Z)
    (h : ∀ i j k, A.val (x i) (y j) (z k) = B.val i j k) : s.f B ≤ s.f A := by
  apply s.image ⟨fun i => point (x i),fun j => point (y j),fun k => point (z k)⟩
  funext i j k
  simpa only [Maps.act,point_sum] using h i j k

theorem power (A : Tensor K) (m : ℕ) : s.f A ^ m ≤ s.f (tensorPower A m) := by
  induction m with
  | zero =>
    rw [pow_zero,← Nat.cast_one (R:=ℝ),← s.diag]
    apply s.select (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    intro i j k
    simp [tensorPower,Subsingleton.elim i j,Subsingleton.elim j k]
  | succ m ih =>
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (s.nonneg _)).trans ?_
    rw [← s.mul]
    apply s.select (B:=A.prod (tensorPower A m)) (A:=tensorPower A (m+1))
      (fun i => Fin.cons i.1 i.2) (fun j => Fin.cons j.1 j.2)
      (fun k => Fin.cons k.1 k.2)
    intro i j k
    simp only [tensorPower,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem linear_combination {α : Type} [Fintype α] (a : α → Coeff K I) (c : α → K) :
    s.f ⟨I,∑ i, c i • a i⟩ ≤ ∑ i, s.f ⟨I,a i⟩ := by
  suffices ∀ t : Finset α, s.f ⟨I,∑ i ∈ t, c i • a i⟩ ≤ ∑ i ∈ t, s.f ⟨I,a i⟩ from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,← Nat.cast_zero (R:=ℝ),← s.diag]
    apply s.image ⟨0,0,0⟩
    funext i j k
    simp [Maps.act]
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← s.sum]
    let merge {α : Type} (a : α) := Sum.elim (point (K:=K) a) (point (K:=K) a)
    let scaled (a : I.X) := Sum.elim (fun j => c i*point a j) (point (K:=K) a)
    apply s.image ⟨scaled,merge,merge⟩
    funext j k l
    let v := ∑ x ∈ t, c x • a x
    let T := (⟨I,a i⟩ : Tensor K).sum ⟨I,v⟩
    change (∑ x : I.X ⊕ I.X, scaled j x * ∑ y : I.Y ⊕ I.Y, merge k y *
      ∑ z : I.Z ⊕ I.Z, merge l z * T.val x y z) = c i * a i j k l + v j k l
    simp [Fintype.sum_sum_type,T,Tensor.sum,scaled,merge,mul_assoc,← mul_sum]

theorem polynomial_loss (t : Coeff K I) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ p, Test K I p → (∀ v, s.f ⟨I,v⟩ ≤ L → p v = 0) → p t = 0) (m : ℕ) :
    s.f ⟨I,t⟩ ^ m ≤ ((m:ℝ)+1)^Fintype.card (Index I) * L^m := by
  let S := {v : Coeff K I // s.f ⟨I,v⟩ ≤ L}
  obtain ⟨n,hn,f,c,hf⟩ := interpolate_family (⟨I,t⟩ : Tensor K) (fun v : S => v.val)
    (fun p hp hz => h p hp (fun v h => hz ⟨v,h⟩)) m
  let W : Format := ⟨Fin m → I.X,Fin m → I.Y,Fin m → I.Z⟩
  let y (i : Fin n) : Coeff K W := (tensorPower (⟨I,(f i).val⟩ : Tensor K) m).val
  have eq : tensorPower (⟨I,t⟩ : Tensor K) m = ⟨W,∑ i, c i • y i⟩ := by
    refine congrArg (Tensor.mk W) ?_
    funext i j k
    have e := hf (histogram (fun r => (i r,j r,k r)))
    simpa only [evaluate,entry,tensorPower,y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  have aux : ∀ T : Tensor K, ∀ m : ℕ, s.f (tensorPower T m) ≤ s.f T ^ m := by
    intro T m
    induction m with
    | zero =>
      rw [pow_zero,← Nat.cast_one (R:=ℝ),← s.diag]
      apply s.select (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))
      intro i j k
      simp [tensorPower]
    | succ m ih =>
      rw [pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (s.nonneg _))
      rw [← s.mul]
      apply s.select (B:=tensorPower T (m+1)) (A:=T.prod (tensorPower T m))
        (fun i => (i 0,fun a => i a.succ)) (fun j => (j 0,fun a => j a.succ))
        (fun k => (k 0,fun a => k a.succ))
      intro i j k
      simp only [tensorPower,Fin.prod_univ_succ]
  refine (s.power _ m).trans ?_
  rw [eq]
  refine (s.linear_combination y c).trans ?_
  refine (sum_le_sum (g:=fun _ => L^m) (fun i _ =>
    (aux ⟨I,(f i).val⟩ m).trans (pow_le_pow_left₀ (s.nonneg _) (f i).property _))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (pow_nonneg hL m)

theorem closed (I : Format) (L : ℝ) : Closed I (fun v => s.f ⟨I,v⟩ ≤ L) := by
  intro t h
  have pn : 0 ≤ L := by
    by_contra! neg
    exact one_ne_zero (h _ (Test.const 1) fun v hv =>
      (neg.not_ge ((s.nonneg _).trans hv)).elim)
  rcases pn.eq_or_lt with eq|pos
  · simpa only [← eq,pow_one,mul_zero] using s.polynomial_loss t L pn h 1
  by_contra! bad
  have pt := pos.trans bad
  have d : 0 < log (s.f ⟨I,t⟩) - log L := sub_pos.mpr (log_lt_log pos bad)
  let D := Fintype.card (Index I)
  obtain ⟨m,hm⟩ := (Blocks.absorb 1 D _ (by positivity) d).exists
  have cost := log_le_log (pow_pos pt m) (s.polynomial_loss t L pn h m)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at cost
  have top := mul_le_mul_of_nonneg_left
    (log_le_log (show (0:ℝ) < m+1 by positivity) (show (m:ℝ)+1 ≤ m+2 by linarith))
    (Nat.cast_nonneg (α:=ℝ) D)
  change (m:ℝ)*log (s.f ⟨I,t⟩) ≤ D*log ((m:ℝ)+1)+m*log L at cost
  linarith only [cost,hm,top]

def toSpectrum : Spectrum K where
  f := s.f
  nonneg := s.nonneg
  diag := s.diag
  sum := s.sum
  mul := s.mul
  restrict := s.restrict
  closed := s.closed

end PreSpectrum
end BorderRank
