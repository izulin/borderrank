import BorderRank.SteeringCopies
import BorderRank.SteeringWidth

/-!
Simultaneous processing of the Farey tree. At each node disjoint pieces
of the reader wire test which side of the split the held exponent occupies.
The two resulting batches are independent and can be recursed on separately.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {H K J V a b : ℕ} {S : Type} [Fintype S]

namespace Farey

def add (t : Farey) (v : Wedge → ℕ) : ℕ :=
  match t with
  | leaf f => v f
  | split _ _ l r => l.add v + r.add v

def covers (g : S → Band H 0) (f : Wedge) : Prop :=
  ∀ w : Band H 0, f.p*excess w < f.d*xpos w → f.e*xpos w < f.q*excess w →
    ∃ i, g i = w

abbrev Lo (a b : ℕ) (g : S → Band H 0) :=
  { i : S // b*xpos (g i) < a*excess (g i) }
abbrev Hi (a b : ℕ) (g : S → Band H 0) :=
  { i : S // a*excess (g i) < b*xpos (g i) }

def low (a b : ℕ) (g : S → Band H 0) : Lo a b g → Band H 0 := fun i => g i.val
def high (a b : ℕ) (g : S → Band H 0) : Hi a b g → Band H 0 := fun i => g i.val

omit [Fintype S] in
theorem covers_lo {g : S → Band H 0} {f : Wedge}
    (hb : 0 < b) (h : b*f.q ≤ a*f.e) (hg : covers g f) :
    covers (low a b g) f := by
  intro w hl hr
  obtain ⟨i,rfl⟩ := hg w hl hr
  refine ⟨⟨i, Nat.lt_of_mul_lt_mul_left (a:=f.e) ?_⟩, rfl⟩
  calc
    _ = b*(f.e*xpos (g i)) := by ring
    _ < b*(f.q*excess (g i)) := Nat.mul_lt_mul_of_pos_left hr hb
    _ = b*f.q*excess (g i) := by ring
    _ ≤ a*f.e*excess (g i) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

omit [Fintype S] in
theorem covers_hi {g : S → Band H 0} {f : Wedge}
    (hb : 0 < b) (h : a*f.d ≤ b*f.p) (hg : covers g f) :
    covers (high a b g) f := by
  intro w hl hr
  obtain ⟨i,rfl⟩ := hg w hl hr
  refine ⟨⟨i, Nat.lt_of_mul_lt_mul_left (a:=f.d) ?_⟩, rfl⟩
  calc
    _ = a*f.d*excess (g i) := by ring
    _ ≤ b*f.p*excess (g i) := Nat.mul_le_mul_right _ h
    _ = b*(f.p*excess (g i)) := by ring
    _ < b*(f.d*xpos (g i)) := Nat.mul_lt_mul_of_pos_left hl hb
    _ = _ := by ring

theorem All.combine {t : Farey} {p q r : Wedge → Prop} (h : t.All p)
    (g : t.All q) (step : ∀ f, p f → q f → r f) : t.All r := by
  induction t with
  | leaf f => exact step f h g
  | split _ _ _ _ il ir => exact ⟨il h.1 g.1,ir h.2 g.2⟩

theorem All.full (t : Farey) {p : Wedge → Prop} (step : ∀ f, p f) : t.All p := by
  induction t with
  | leaf f => exact step f
  | split _ _ _ _ il ir => exact ⟨il,ir⟩

/-- Interfaces to the single-sector tensor degeneration. -/
def task (H K J : ℕ) (v c : Wedge → ℕ) (T : Tensor F) (f : Wedge) :=
  ∀ {S : Type} [Fintype S] (g : S → Band H 0), covers g f →
    Deg (copies J (wired (v f) (sector F K g))) (copies (c f) T)

theorem batch {t : Farey} {v c : Wedge → ℕ} {T : Tensor F} (valid : t.Valid)
    (work : t.All (task H K J v c T)) (g : S → Band H 0) (hg : t.All (covers g)) :
    Deg (copies J (wired (t.add v) (sector F K g))) (copies (t.add c) T) := by
  induction t generalizing S with
  | leaf f =>
    change task H K J v c T f at work
    exact work g hg
  | split a b l r il ir =>
    obtain ⟨hl,hr,hb,lo,hi⟩ := valid
    apply (independently_both J (refine_sectors (a:=a) (b:=b) F g
      (fun i : Lo a b g => i.val) (fun i : Hi a b g => i.val)
      (fun i => i.property) (fun i => i.property) K (l.add v) (r.add v))).trans
    have l' := il hl work.1 (low a b g) (lo.combine hg.1 fun _ => covers_lo hb)
    have r' := ir hr work.2 (high a b g) (hi.combine hg.2 fun _ => covers_hi hb)
    exact (l'.sum r').trans (join_copies T _ _)

theorem budget {t : Farey} {v : Wedge → ℕ} {B : ℝ}
    (h : t.All (fun f => (v f:ℝ) ≤ B * mass f)) : (t.add v:ℝ) ≤ B*t.total mass := by
  induction t with
  | leaf _ => exact h
  | split a b l r il ir =>
    rw [add,total,Nat.cast_add,mul_add]
    exact add_le_add (il h.1) (ir h.2)

theorem yield {t : Farey} {c : Wedge → ℕ} {w : Wedge → ℝ} {B : ℝ}
    (h : t.All (fun f => B*w f ≤ (c f:ℝ)+1)) :
    B*t.total w ≤ (t.add c:ℝ) + (t.count:ℝ) := by
  induction t with
  | leaf f => simpa only [total,add,count,Nat.cast_one] using (show B*w f ≤ (c f:ℝ)+1 from h)
  | split a b l r il ir =>
    rw [add,total,count,Nat.cast_add,Nat.cast_add,mul_add]
    linarith only [il h.1, ir h.2]

end Farey
end BorderRank.Steering
