import BorderRank.TrackingEffect

/-! The finite stopping problem. A decision may start a new run, in
which case it chooses a new list of integer targets. Within a run it
can test the accumulated gains at every halving. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
variable {r n L : ℕ} {δ : ℝ} {v : Triple}

def Allowed (r : ℕ) :=
  {l : Targets.Plan // l.length = r ∧ ∀ i, r ≤ 16*l.count i}

namespace Allowed

instance : Fintype (Allowed r) := by
  let f : Allowed r → Fin r → Fin 3 := fun l i => l.val[i.val]'(by rw [l.property.1];exact i.isLt)
  apply Fintype.ofInjective f
  intro l k e
  apply Subtype.ext
  apply List.ext_getElem (l.property.1.trans k.property.1.symm)
  intro i hi _
  exact congrFun e ⟨i,by rwa [← l.property.1]⟩

def move (a : Allowed r) := Targets.halving a.val

def run (a : Allowed r) (δ : ℝ) (n : ℕ) := Move.rounded δ ((List.replicate n a.move).flatten)

theorem first_step (a : Allowed r) (δ : ℝ) (n : ℕ) (x : Position) (f : Position → ℝ) :
    (a.run δ (n+1) x).expect f =
      (Move.rounded δ a.move x).expect (fun y => (a.run δ n y).expect f) := by
  unfold run
  rw [List.replicate_succ,List.flatten_cons]
  generalize (List.replicate n a.move).flatten = bs
  generalize a.move = as
  induction as generalizing x with
  | nil => rfl
  | cons b as ih => rw [List.cons_append,Move.rounded_step,Move.rounded_step,ih,ih]

def option (a : Allowed r) (δ : ℝ) (f : ℕ → Position → ℝ) : ℕ → ℕ → Position → ℝ
  | 0,n,x => f n x
  | k+1,n,x => max (f n x)
    ((Move.rounded δ a.move x).expect (a.option δ f k (n+1)))

def test (a : Allowed r) (L : ℕ) (δ : ℝ) (f : ℕ → Position → ℝ)
    (n : ℕ) := a.option δ f (L-n) n

theorem now (a : Allowed r) (L : ℕ) (δ : ℝ) (f : ℕ → Position → ℝ)
    (n : ℕ) (x : Position) : f n x ≤ a.test L δ f n x := by
  unfold test
  cases L-n with
  | zero => rfl
  | succ k => exact le_max_left _ _

theorem later (a : Allowed r) (δ : ℝ) (f : ℕ → Position → ℝ)
    {k : ℕ} (hn : n+k ≤ L) (x : Position) :
    (a.run δ k x).expect (a.test L δ f (n+k)) ≤ a.test L δ f n x := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih =>
    rw [a.first_step,show n+(k+1)=n+1+k by omega]
    apply le_trans ((Move.rounded δ a.move x).mono (fun y => ih (n := n+1) (by omega) y))
    unfold test
    rw [show L-n=L-(n+1)+1 by omega,option]
    exact le_max_right _ _

theorem bounded (a : Allowed r) (L : ℕ) (δ : ℝ) {f : ℕ → Position → ℝ}
    (hf : ∀ n x, f n x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (x : Position) :
    a.test L δ f n x ∈ Set.Icc (0:ℝ) 1 := by
  unfold test
  generalize L-n = k
  induction k generalizing n x with
  | zero => exact hf n x
  | succ k ih =>
    rw [option]
    refine ⟨(hf n x).1.trans (le_max_left _ _),max_le (hf n x).2 ?_⟩
    exact ((Move.rounded δ a.move x).mono (g := fun _ => 1)
      (fun y => (ih (n+1) y).2)).trans_eq (Law.expect_const ..)

end Allowed

def Pattern.allowed (a : Pattern v r) : Allowed r := ⟨a.list,a.len,a.dense⟩
theorem Pattern.runs (a : Pattern v r) (δ : ℝ) (n : ℕ) :
    a.allowed.run δ n = a.law δ n := by
  have h : (List.replicate n a.allowed.move).flatten = a.stream n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih,stream];rfl
  rw [Allowed.run,h,law]

structure Arena where
  r : ℕ
  δ : ℝ
  L : ℕ
  base : Allowed r

namespace Arena

variable (A : Arena)
def value (f : ℕ → Position → ℝ) : ℕ → ℕ → Position → ℝ
  | 0 => f
  | d+1 => fun n x =>
    Finset.univ.sup' ⟨A.base,Finset.mem_univ _⟩
      (fun a => a.test A.L A.δ (value f d) n x)

variable (f : ℕ → Position → ℝ) (d n : ℕ) (x : Position)

theorem accepts (a : Allowed A.r) :
    a.test A.L A.δ (A.value f d) n x ≤ A.value f (d+1) n x := by
  rw [value]
  exact Finset.le_sup' (fun a : Allowed A.r => a.test A.L A.δ (A.value f d) n x)
    (Finset.mem_univ a)

theorem selects : ∃ a : Allowed A.r,
    A.value f (d+1) n x = a.test A.L A.δ (A.value f d) n x := by
  rw [value]
  obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_sup'
    (show Finset.univ.Nonempty from ⟨A.base,Finset.mem_univ _⟩) (fun a => a.test A.L A.δ (A.value f d) n x)
  exact ⟨a,eq⟩

theorem skip : A.value f d n x ≤ A.value f (d+1) n x :=
  (A.base.now _ _ _ _ _).trans (A.accepts _ _ _ _ _)

theorem defer (a : Pattern v A.r) {k : ℕ} (h : n+k ≤ A.L) :
    (a.law A.δ k x).expect (A.value f d (n+k)) ≤ A.value f (d+1) n x := by
  rw [← a.runs]
  exact ((a.allowed.run A.δ k x).mono (a.allowed.now _ _ _ _)).trans
    ((a.allowed.later A.δ _ h x).trans (A.accepts _ _ _ _ _))

theorem bounded {g : ℕ → Position → ℝ} (h : ∀ i y, g i y ∈ Set.Icc (0:ℝ) 1) :
    A.value g d n x ∈ Set.Icc (0:ℝ) 1 := by
  induction d generalizing n x with
  | zero => exact h n x
  | succ d ih =>
    obtain ⟨a,ha⟩ := A.selects g d n x
    rw [ha]
    exact a.bounded _ _ (fun i y => ih i y) n x

end Arena
end BorderRank.Tracking
