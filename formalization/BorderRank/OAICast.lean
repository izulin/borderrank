import OAI.LinearAlgebra.MatrixExponent.Spectral.Place
import BorderRank.OAISpecialize
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Transfer of each finite restriction to finite residue fields

Choose representatives of tensors once. Reducing them to
finite residue fields gives a map of sets. Each fixed sum, product, placement
and restriction is preserved eventually, which suffices for taking limits.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open OAI.LinearAlgebra.MatrixExponent.Spectral
open Filter Finset
namespace BorderRank.OAI

open scoped Classical
namespace Tower
variable {F : Type} [Field F] (P : Tower F) {S T : Type} [Fintype S] [Fintype T]

def Matches (q : F) (v : ∀ n, P.K n) := ∀ᶠ n in atTop, P.reduce n q = v n

theorem same (q : F) : P.Matches q (fun n => P.reduce n q) :=
  Eventually.of_forall fun _ => rfl

variable {P} {q r : F} {u v : ∀ n, P.K n}

theorem Matches.add (hq : P.Matches q u) (hr : P.Matches r v) :
    P.Matches (q+r) (fun n => u n + v n) := by
  filter_upwards [hq,hr,P.eventually_add q r] with n h k e
  exact e.trans (congrArg₂ (· + ·) h k)

theorem Matches.mul (hq : P.Matches q u) (hr : P.Matches r v) :
    P.Matches (q*r) (fun n => u n * v n) := by
  filter_upwards [hq,hr,P.eventually_mul q r] with n h k e
  exact e.trans (congrArg₂ (· * ·) h k)

theorem Matches.sum {I : Type} [Fintype I] {f : I → F} {g : ∀ n, I → P.K n}
    (h : ∀ i, P.Matches (f i) (fun n => g n i)) :
    P.Matches (∑ i, f i) (fun n => ∑ i, g n i) := by
  classical
  suffices ∀ s : Finset I, P.Matches (∑ i ∈ s, f i) (fun n => ∑ i ∈ s, g n i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Matches]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem Matches.prod {I : Type} [Fintype I] {f : I → F} {g : ∀ n, I → P.K n}
    (h : ∀ i, P.Matches (f i) (fun n => g n i)) :
    P.Matches (∏ i, f i) (fun n => ∏ i, g n i) := by
  classical
  suffices ∀ s : Finset I, P.Matches (∏ i ∈ s, f i) (fun n => ∏ i ∈ s, g n i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Matches]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

variable (P)

def raw (n : Finset F) (A : Raw F S) : Raw (P.K n) S :=
  ⟨A.leg,A.term,fun i s x => P.reduce n (A.factor i s x)⟩

theorem coeff (A : Raw F S) (x : ∀ s, A.leg s) :
    P.Matches (A.coeff x) (fun n => (P.raw n A).coeff x) := by
  unfold Raw.coeff
  exact Matches.sum fun _ => Matches.prod fun _ => P.same _

theorem restricts [DecidableEq S] {A B : Raw F S} (h : A.Restricts B) :
    ∀ᶠ n in atTop, (P.raw n A).Restricts (P.raw n B) := by
  obtain ⟨L,e⟩ := h
  have q (x : ∀ s, B.leg s) : P.Matches (B.coeff x) (fun n =>
      ∑ i : A.term, ∏ s, ∑ y : A.leg s, P.reduce n (L s (x s) y)*(P.raw n A).factor i s y) := by
    rw [e]
    exact Matches.sum fun _ => Matches.prod fun _ => Matches.sum fun _ =>
      (P.same _).mul (P.same _)
  have z : ∀ᶠ n in atTop, ∀ x : ∀ s, B.leg s, (P.raw n B).coeff x =
      ∑ i : A.term, ∏ s, ∑ y : A.leg s, P.reduce n (L s (x s) y)*(P.raw n A).factor i s y := by
    apply eventually_all.mpr
    intro x
    filter_upwards [q x,P.coeff B x] with n h₁ h₂
    exact h₂.symm.trans h₁
  exact z.mono fun n hn => ⟨fun s x y => P.reduce n (L s x y),hn⟩

def image (n : Finset F) (A : Tensor F S) : Tensor (P.K n) S :=
  Tensor.ofRaw (P.raw n (Quotient.out A))

theorem out (A : Tensor F S) : Tensor.ofRaw (Quotient.out A) = A := Quotient.out_eq _

theorem image_raw [DecidableEq S] (A : Raw F S) :
    ∀ᶠ n in atTop, P.image n (Tensor.ofRaw A) = Tensor.ofRaw (P.raw n A) := by
  have h : Quotient.out (Tensor.ofRaw A) ≈ A := Quotient.mk_out _
  filter_upwards [P.restricts h.1,P.restricts h.2] with n a b
  exact Tensor.ofRaw_eq ⟨a,b⟩

theorem image_le [DecidableEq S] {A B : Tensor F S} (h : A ≤ B) :
    ∀ᶠ n in atTop, P.image n A ≤ P.image n B := by
  have k : Tensor.ofRaw (Quotient.out A) ≤ Tensor.ofRaw (Quotient.out B) := by rwa [out,out]
  exact P.restricts k

theorem image_zero [DecidableEq S] :
    ∀ᶠ n in atTop, P.image n (0 : Tensor F S) = 0 := by
  filter_upwards [P.image_raw (0 : Raw F S)] with n hn
  refine hn.trans (Tensor.ofRaw_eq (B:=0) (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_))
  exact fun (i : Empty) => i.elim

theorem image_one [DecidableEq S] :
    ∀ᶠ n in atTop, P.image n (1 : Tensor F S) = 1 := by
  filter_upwards [P.image_raw (1 : Raw F S)] with n hn
  refine hn.trans (Tensor.ofRaw_eq (B:=1) (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_))
  intro _ _ _
  exact P.reduce_one n

theorem image_add [DecidableEq S] (A B : Tensor F S) :
    ∀ᶠ n in atTop, P.image n (A+B) = P.image n A + P.image n B := by
  induction A using Quotient.inductionOn with | _ a =>
  induction B using Quotient.inductionOn with | _ b =>
  change ∀ᶠ n in atTop, P.image n (Tensor.ofRaw (a+b)) =
    P.image n (Tensor.ofRaw a) + P.image n (Tensor.ofRaw b)
  filter_upwards [P.image_raw (a+b),P.image_raw a,P.image_raw b] with n hn ha hb
  rw [hn,ha,hb,← Tensor.ofRaw_add]
  apply Tensor.ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  intro i s x
  change a.term ⊕ b.term at i
  change a.leg s ⊕ b.leg s at x
  cases i <;> cases x <;> first | rfl | exact P.reduce_zero n

theorem image_mul [DecidableEq S] (A B : Tensor F S) :
    ∀ᶠ n in atTop, P.image n (A*B) = P.image n A * P.image n B := by
  induction A using Quotient.inductionOn with | _ a =>
  induction B using Quotient.inductionOn with | _ b =>
  change ∀ᶠ n in atTop, P.image n (Tensor.ofRaw (a*b)) =
    P.image n (Tensor.ofRaw a) * P.image n (Tensor.ofRaw b)
  have e : ∀ᶠ n in atTop, ∀ (i : a.term × b.term) (s : S) (x : a.leg s × b.leg s),
      (P.raw n (a*b)).factor i s x = (P.raw n a*P.raw n b).factor i s x := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro x
    exact (P.same (a.factor i.1 s x.1)).mul (P.same (b.factor i.2 s x.2))
  filter_upwards [P.image_raw (a*b),P.image_raw a,P.image_raw b,e] with n hn ha hb he
  rw [hn,ha,hb,← Tensor.ofRaw_mul]
  exact Tensor.ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) he)

theorem image_place [DecidableEq S] [DecidableEq T] (f : S → T) (A : Tensor F S) :
    ∀ᶠ n in atTop, P.image n (Tensor.place f A) = Tensor.place f (P.image n A) := by
  induction A using Quotient.inductionOn with | _ a =>
  change ∀ᶠ n in atTop, P.image n (Tensor.ofRaw (a.group f)) =
    Tensor.place f (P.image n (Tensor.ofRaw a))
  have e : ∀ᶠ n in atTop, ∀ (i : a.term) (s : T) (x : (a.group f).leg s),
      (P.raw n (a.group f)).factor i s x = ((P.raw n a).group f).factor i s x := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro x
    change P.Matches (∏ t : Raw.Fiber f s, a.factor i t (x t))
      (fun n => ∏ t : Raw.Fiber f s, (P.raw n a).factor i t (x t))
    exact Matches.prod fun _ => P.same _
  filter_upwards [P.image_raw (a.group f),P.image_raw a,e] with n hn ha he
  rw [hn,ha,Tensor.place_ofRaw]
  exact Tensor.ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) he)

theorem image_wire [DecidableEq S] (i j : S) :
    ∀ᶠ n in atTop, P.image n (Tensor.wire F i j 2) = Tensor.wire (P.K n) i j 2 := by
  filter_upwards [P.image_raw (Raw.wire F i j 2)] with n hn
  refine hn.trans (Tensor.ofRaw_eq (B:=Raw.wire _ i j 2)
    (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_))
  intro u s x
  change Fin 2 at u x
  change P.reduce n (if x = Raw.port {i,j} s u then 1 else 0 : F) =
    (if x = Raw.port {i,j} s u then 1 else 0)
  split <;> simp

theorem image_two [DecidableEq S] :
    ∀ᶠ n in atTop, P.image n (2 : Tensor F S) = 2 := by
  filter_upwards [P.image_add (1 : Tensor F S) 1,P.image_one (S:=S)] with n h e
  rwa [one_add_one_eq_two,e,one_add_one_eq_two] at h

theorem bound [Nonempty S] (A : Tensor F S) (n : Finset F) :
    P.image n A ≤ (Fintype.card (Quotient.out A).term : Tensor (P.K n) S) :=
  Tensor.le_term_count (P.raw n (Quotient.out A))

end Tower
end BorderRank.OAI
