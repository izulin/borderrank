import BorderRank.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Rat

/-!
# Geometric border rank over infinite fields of a given characteristic

A polynomial equation for the rank-r parametrization is a linear
relation among monomials after substitution. The substitution has
natural number coefficients. Thus an additive functional between
fields of equal characteristic transports the equation. Choosing a
functional that detects the value at the proposed target transports a
separating equation as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Characteristic
open MvPolynomial
universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] {I : Format}

theorem detect {x : K} (hx : x ≠ 0) (h : ringChar K = ringChar L) : ∃ f : K →+ L, f x = 1 := by
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have : CharP L p := by unfold p;rw [h];exact ringChar.charP L
  rcases CharP.char_is_prime_or_zero K p with hp|hp
  · have : Fact p.Prime := ⟨hp⟩
    let := (ZMod.castHom (dvd_refl p) K).toAlgebra
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hx
    exact ⟨(ZMod.castHom (dvd_refl p) L).toAddMonoidHom.comp f.toAddMonoidHom,by simp [hf]⟩
  · have : CharZero K := (CharP.charP_zero_iff_charZero K).mp (hp ▸ (inferInstance : CharP K p))
    have : CharZero L := (CharP.charP_zero_iff_charZero L).mp (hp ▸ (inferInstance : CharP L p))
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hx
    exact ⟨(Rat.castHom L).toAddMonoidHom.comp f.toAddMonoidHom,by simp [hf]⟩

abbrev Term (I : Format) := List (I.X × I.Y × I.Z)
abbrev Code (K : Type u) (I : Format) := List (K × Term I)

def mono {R : Type*} [CommSemiring R] (a : Term I) (t : I.X → I.Y → I.Z → R) :=
  (a.map (fun i => t i.1 i.2.1 i.2.2)).prod

def run (c : Code K I) (t : Coeff K I) :=
  (c.map (fun a => a.1 * mono a.2 t)).sum

theorem test_mono (a : Term I) : Test K I (mono a) := by
  induction a with
  | nil => exact Test.const (I:=I) (1:K)
  | cons i a ih =>
    have h := Test.mul (.coord i.1 i.2.1 i.2.2) ih
    exact (show mono (i::a) = (fun t : Coeff K I => t i.1 i.2.1 i.2.2*mono a t) by
      funext t;simp [mono]) ▸ h

theorem test_run (c : Code K I) : Test K I (run c) := by
  induction c with
  | nil => exact Test.const 0
  | cons a c ih =>
    rw [show run (a::c) = (fun t => a.1*mono a.2 t + run c t) by funext t;simp [run]]
    exact ((Test.const a.1).mul (test_mono _)).add ih

def product (c d : Code K I) : Code K I :=
  c.flatMap fun a => d.map fun b => (a.1*b.1,a.2++b.2)

theorem run_product (c d : Code K I) (t : Coeff K I) :
    run (product c d) t = run c t * run d t := by
  induction c with
  | nil => simp [product,run]
  | cons a c ih =>
    have e : run (d.map fun b => (a.1*b.1,a.2++b.2)) t = a.1*mono a.2 t * run d t := by
      unfold run
      rw [← List.sum_map_mul_left,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      simp [mono]
      ring
    rw [show product (a::c) d = (d.map fun b => (a.1*b.1,a.2++b.2)) ++ product c d from rfl]
    unfold run at *
    rw [List.map_append,List.sum_append,e,ih,List.map_cons,List.sum_cons,add_mul]

theorem encode {p : Coeff K I → K} (h : Test K I p) : ∃ c : Code K I, run c = p := by
  induction h with
  | const x => exact ⟨[(x,[])],by funext t;simp [run,mono]⟩
  | coord i j k => exact ⟨[(1,[(i,j,k)])],by funext t;simp [run,mono]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨c,rfl⟩ := h₁
    obtain ⟨d,rfl⟩ := h₂
    exact ⟨c++d,by funext t;simp [run]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨c,rfl⟩ := h₁
    obtain ⟨d,rfl⟩ := h₂
    exact ⟨product c d,funext (run_product c d)⟩

def shift (f : K →+ L) (c : Code K I) : Code L I := c.map fun a => (f a.1,a.2)

theorem shift_nat (f : K →+ L) (x : K) (n : ℕ) : f (x*n) = f x*n := by
  rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,mul_comm]

variable {σ : Type}

def expand (c : Code K I) (T : I.X → I.Y → I.Z → MvPolynomial σ ℕ) : MvPolynomial σ K :=
  (c.map fun a => C a.1 * MvPolynomial.map (Nat.castRingHom K) (mono a.2 T)).sum

theorem shift_coeff (f : K →+ L) (c : Code K I) (T : I.X → I.Y → I.Z → MvPolynomial σ ℕ)
    (m : σ →₀ ℕ) : (expand (shift f c) T).coeff m = f ((expand c T).coeff m) := by
  induction c with
  | nil => simp [expand,shift]
  | cons a c ih =>
    unfold expand shift at *
    simp only [List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_map,
      Nat.coe_castRingHom,map_add,shift_nat,ih]

theorem eval_expand (c : Code K I) (T : I.X → I.Y → I.Z → MvPolynomial σ ℕ)
    (w : σ → K) :
    eval w (expand c T) =
      run c (fun i j k => eval w (MvPolynomial.map (Nat.castRingHom K) (T i j k))) := by
  simp only [expand,mono,run,map_list_sum,List.map_map,Function.comp_def,
    map_mul,eval_C,map_list_prod]

abbrev Variables (I : Format) (r : ℕ) :=
  (I.X × Fin r) ⊕ (I.Y × Fin r) ⊕ (I.Z × Fin r)

def model (I : Format) (r : ℕ) : I.X → I.Y → I.Z → MvPolynomial (Variables I r) ℕ :=
  fun i j k => ∑ l : Fin r, X (.inl (i,l)) * (X (.inr (.inl (j,l))) * X (.inr (.inr (k,l))))

variable {r : ℕ}

def param (w : Variables I r → K) : Maps K (unitTensor K r).shape I :=
  ⟨fun i l => w (.inl (i,l)),fun j l => w (.inr (.inl (j,l))),fun k l => w (.inr (.inr (k,l)))⟩

def coords (f : Maps K (unitTensor K r).shape I) : Variables I r → K
  | .inl (i,l) => f.x i l
  | .inr (.inl (j,l)) => f.y j l
  | .inr (.inr (k,l)) => f.z k l

theorem parametric (w : Variables I r → K) (c : Code K I) :
    eval w (expand c (model I r)) = run c ((param w).act (unitTensor K r).val) := by
  rw [eval_expand]
  apply congrArg (run c)
  funext i j k
  rw [Maps.diagonal (A:=⟨I,0⟩)]
  simp only [model,map_sum,map_mul,map_X,eval_X,param]

theorem equations [Infinite K] (f : K →+ L) (c : Code K I)
    (hz : ∀ g : Maps K (unitTensor K r).shape I, run c (g.act (unitTensor K r).val) = 0)
    (g : Maps L (unitTensor L r).shape I) :
    run (shift f c) (g.act (unitTensor L r).val) = 0 := by
  have h : expand c (model I r) = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [parametric,hz,map_zero]
  have h' : expand (shift f c) (model I r) = 0 := by
    apply MvPolynomial.ext
    intro m
    rw [shift_coeff,h]
    simp
  have p : param (coords g) = g := by rfl
  rw [← p,← parametric,h',map_zero]

theorem cast_mono (R : Type*) [CommSemiring R] (w : Term I) (t : I.X → I.Y → I.Z → ℕ) :
    mono w (fun i j k => (t i j k:R)) = ((mono (R:=ℕ) w t:ℕ):R) := by simp [mono,Function.comp_def]

theorem shift_run (f : K →+ L) (c : Code K I) (t : I.X → I.Y → I.Z → ℕ) :
    run (shift f c) (fun i j k => (t i j k:L)) = f (run c (fun i j k => (t i j k:K))) := by
  induction c with
  | nil => simp [run,shift]
  | cons a c ih =>
    unfold run shift at *
    simp only [cast_mono] at ih
    simp only [List.map_cons,List.sum_cons,map_add,ih,cast_mono,shift_nat]

theorem transfer [Infinite K] (h : ringChar K = ringChar L)
    (t : I.X → I.Y → I.Z → ℕ)
    (d : unitTensor L r ⊵ ⟨I,fun i j k => (t i j k:L)⟩) :
    unitTensor K r ⊵ ⟨I,fun i j k => (t i j k:K)⟩ := by
  intro p hp hz
  obtain ⟨c,rfl⟩ := encode hp
  by_contra h'
  obtain ⟨f,hf⟩ := detect h' h
  have h₀ := d _ (test_run (shift f c)) (equations f c hz)
  exact one_ne_zero (hf.symm.trans ((shift_run f c t).symm.trans h₀))

def matrix (a b c : ℕ) : Format := (mm ℚ a b c).shape
def integral (a b c : ℕ) : (matrix a b c).X → (matrix a b c).Y → (matrix a b c).Z → ℕ :=
    fun i j k => if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0

theorem integral_eq (R : Type*) [Field R] (a b c : ℕ) :
    (⟨matrix a b c,fun i j k => (integral a b c i j k:R)⟩ : Tensor R) = mm R a b c := by
  apply congrArg (Tensor.mk (matrix a b c))
  funext i j k
  simp [integral]

theorem price_le [Infinite K] (h : ringChar K = ringChar L) (a b c : ℕ) :
    br (mm K a b c) ≤ br (mm L a b c) := by
  apply br_le
  rw [← integral_eq K]
  apply transfer h (integral a b c)
  rw [integral_eq L]
  exact realizes _

theorem price_eq [Infinite K] [Infinite L] (h : ringChar K = ringChar L) (a b c : ℕ) :
    br (mm K a b c) = br (mm L a b c) :=
  le_antisymm (price_le h a b c) (price_le h.symm a b c)

end BorderRank.Characteristic
