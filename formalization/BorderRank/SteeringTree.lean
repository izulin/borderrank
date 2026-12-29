import BorderRank.SteeringFarey
import BorderRank.Tripod

/-! Binary partitions of the unit interval by rational slopes. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
inductive Farey where
  | leaf : Wedge → Farey
  | split : ℕ → ℕ → Farey → Farey → Farey

namespace Farey

def All (t : Farey) (p : Wedge → Prop) : Prop :=
  match t with
  | leaf f => p f
  | split _ _ l r => l.All p ∧ r.All p

def Valid (t : Farey) : Prop :=
  match t with
  | leaf _ => True
  | split a b l r => l.Valid ∧ r.Valid ∧ 0 < b ∧
      l.All (fun f => b*f.q ≤ a*f.e) ∧ r.All (fun f => a*f.d ≤ b*f.p)

def count (t : Farey) : ℕ :=
  match t with
  | leaf _ => 1
  | split _ _ l r => l.count + r.count

def total (t : Farey) (c : Wedge → ℝ) : ℝ :=
  match t with
  | leaf f => c f
  | split _ _ l r => l.total c + r.total c

def mass (f : Wedge) := 1 / ((f.d:ℝ)*f.e)

theorem All.imp {t : Farey} {p q : Wedge → Prop} (h : t.All p)
    (impl : ∀ f, p f → q f) : t.All q := by
  induction t with
  | leaf f => exact impl f h
  | split _ _ _ _ il ir => exact ⟨il h.1,ir h.2⟩

end Farey
end BorderRank.Steering
