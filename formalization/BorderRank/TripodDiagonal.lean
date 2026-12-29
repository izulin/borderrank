import BorderRank.TripodRegister
import BorderRank.Thin

/-!
# Appendix C. Diagonal blocks of a family of restrictions

All three target spaces may depend on the member of the family. A
finite direct sum is formed using dependent pairs, retaining each
target's original coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {ι : Type} [Fintype ι] {A : ι → Format}

@[reducible] def frame (A : ι → Format) : Format where
  X := Σ i, (A i).X
  Y := Σ i, (A i).Y
  Z := Σ i, (A i).Z

def crop (T : Coeff K (frame A)) (a : Finset ι) : Tensor K where
  shape := frame (fun i : {i // i ∈ a} => A i.val)
  val i j k := T ⟨i.1.val,i.2⟩ ⟨j.1.val,j.2⟩ ⟨k.1.val,k.2⟩

def slice (T : Coeff K (frame A)) (i : ι) : Tensor K :=
  ⟨A i,fun a b c => T ⟨i,a⟩ ⟨i,b⟩ ⟨i,c⟩⟩

def Block (T : Coeff K (frame A)) : Prop :=
  ∀ (i : (frame A).X) (j : (frame A).Y) (k : (frame A).Z),
    ¬(i.1=j.1 ∧ j.1=k.1) → T i j k = 0

theorem crop_le (T : Coeff K (frame A)) (a : Finset ι) :
    (⟨frame A,T⟩ : Tensor K) ⊵ crop T a :=
  Deg.select (fun i => ⟨i.1.val,i.2⟩) (fun j => ⟨j.1.val,j.2⟩)
    (fun k => ⟨k.1.val,k.2⟩) (fun _ _ _ => rfl)

variable [DecidableEq ι]

theorem crop_insert (T : Coeff K (frame A)) (b : Block T) (a : Finset ι)
    (i : ι) (hi : i ∉ a) : crop T (insert i a) ⊵ (slice T i).sum (crop T a) := by
  let fresh {B : ι → Type} (x : B i) : Σ j : {j // j ∈ insert i a}, B j.val :=
    ⟨⟨i,mem_insert_self _ _⟩,x⟩
  let old {B : ι → Type} (x : Σ j : {j // j ∈ a}, B j.val) :
      Σ j : {j // j ∈ insert i a}, B j.val :=
    ⟨⟨x.1.val,mem_insert_of_mem x.1.property⟩,x.2⟩
  refine Deg.select
    (Sum.elim (fresh (B:=fun j => (A j).X)) (old (B:=fun j => (A j).X)))
    (Sum.elim (fresh (B:=fun j => (A j).Y)) (old (B:=fun j => (A j).Y)))
    (Sum.elim (fresh (B:=fun j => (A j).Z)) (old (B:=fun j => (A j).Z))) ?_
  have e (j : {j // j ∈ a}) : i ≠ j.val := by rintro rfl; exact hi j.property
  rintro (x|x) (y|y) (z|z)
  all_goals first | rfl | (apply b; dsimp only [fresh,old,Sum.elim]; grind)

theorem diagonal_lower (s : Spectrum K) (T : Coeff K (frame A)) (b : Block T) :
    ∑ i, s.f (slice T i) ≤ s.f ⟨frame A,T⟩ := by
  suffices h : ∀ a : Finset ι, ∑ i ∈ a, s.f (slice T i) ≤ s.f (crop T a) from
    (h univ).trans (s.mono (crop_le T univ))
  intro a
  induction a using Finset.induction_on with
  | empty => simpa only [sum_empty] using s.nonneg (crop T ∅)
  | @insert i a hi ih =>
    rw [sum_insert hi]
    have le := s.mono (crop_insert T b a i hi)
    rw [s.sum] at le
    exact (add_le_add le_rfl ih).trans le

def three (A : ι → Format) (i j k : ι) : Format := ⟨(A i).X,(A j).Y,(A k).Z⟩

def mixedMap (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) (i j k : ι) :
    Maps K W.shape (three A i j k) := ⟨(f i).x,(f j).y,(f k).z⟩

def mixed (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) (i j k : ι) :=
  W.image (mixedMap W f i j k)

def joined (W : Tensor K) (f : ∀ i, Maps K W.shape (A i)) : Maps K W.shape (frame A) :=
  ⟨fun a => (f a.1).x a.2,fun b => (f b.1).y b.2,fun c => (f c.1).z c.2⟩

def patch (T : Coeff K (frame A)) (i j k : ι) (v : K) : Coeff K (frame A) :=
  fun x y z => if x.1=i then if y.1=j then if z.1=k then v*T x y z else 0 else 0 else 0

theorem patch_le (s : Spectrum K) (W : Tensor K) (f : ∀ i, Maps K W.shape (A i))
    (i j k : ι) (v : K) :
    s.f ⟨frame A,patch ((joined W f).act W.val) i j k v⟩ ≤ s.f (mixed W f i j k) := by
  apply s.mono
  let x (a : (frame A).X) (b : (A i).X) :=
    if e : a.1=i then v*point (e ▸ a.2 : (A i).X) b else 0
  let y (a : (frame A).Y) (b : (A j).Y) :=
    if e : a.1=j then point (K:=K) (e ▸ a.2 : (A j).Y) b else 0
  let z (a : (frame A).Z) (b : (A k).Z) :=
    if e : a.1=k then point (K:=K) (e ▸ a.2 : (A k).Z) b else 0
  refine Deg.exactImage ⟨x,y,z⟩ ?_
  funext u w t
  obtain ⟨u,a⟩ := u
  obtain ⟨w,b⟩ := w
  obtain ⟨t,c⟩ := t
  dsimp only [Maps.act]
  by_cases e : u=i
  · subst u
    by_cases d : w=j
    · subst w
      by_cases g : t=k
      · subst t
        simp only [x,y,z,dite_true,mul_assoc,← mul_sum,patch,ite_true]
        erw [point_sum,point_sum,point_sum]
        rfl
      · simp [z,patch,g]
    · simp [y,patch,d]
  · simp [x,patch,e]

end BorderRank.Tripod.Sharing
