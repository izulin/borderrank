import BorderRank.TrackingReturns

/-! Appendix H, realization with stopping. A finite list contains the
live states with multiplicities. Completed products wait at absorbing
states. Rounding is charged once per distinct state and transition. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Finset Steering Stock
open scoped Classical
universe u
variable {F : Type u} [Field F] {n : ℕ} {α β : Type}
    {T : Fin n → Tensor F} {p : Fin n → ℝ} {A B : Tensor F} {v w : ℝ}

theorem returns.before (h : returns T p B v) (d : A ⊵ B) (le : w ≤ v) :
    returns T p A w := by
  obtain ⟨m,dm,vm⟩ := h
  exact ⟨m,d.trans dm,le.trans vm⟩

structure Goal (F : Type u) [Field F] (n : ℕ) where
  raw : Fin n → Raw F
  target : Fin n → Tensor F
  payout : Fin n → ℝ
  paid : ∀ i, ofThin (raw i) ⊵ target i

namespace Goal

variable {g : Goal F n} {U : α → Raw F} {V : β → Raw F} {f : α → ℝ} {h : β → ℝ}
    {d e c : ℝ}

def live (g : Goal F n) (U : α → Raw F) : α ⊕ Fin n → Raw F := Sum.elim U g.raw
def value (g : Goal F n) (f : α → ℝ) : α ⊕ Fin n → ℝ := Sum.elim f g.payout

def pays (g : Goal F n) (U : α → Raw F) (f : α → ℝ) (d : ℝ) :=
  ∀ xs : List (α ⊕ Fin n),
    returns g.target g.payout (ofThin (stock (g.live U) xs)) (credit (g.value f) xs - d)

theorem complete (g : Goal F n) (U : α → Raw F) (hf : ∀ i, f i ≤ 0) : g.pays U f 0 := by
  intro xs
  rw [sub_zero]
  induction xs with
  | nil => exact none _ _ _ (by simp [credit])
  | cons i xs ih =>
    have t : returns g.target g.payout (ofThin (g.live U i)) (g.value f i) := by
      cases i with
      | inl i => exact none _ _ _ (hf i)
      | inr i =>
        apply (returns.one _ _ i 1).before _ (by simp [value])
        apply (g.paid i).trans
        exact Deg.select Prod.snd Prod.snd Prod.snd
          (by intro x y z;simp [unitTensor,Subsingleton.elim x.1 y.1,Subsingleton.elim y.1 z.1])
    have split (a b : Raw F) : ofThin (a.sum b) ⊵ (ofThin a).sum (ofThin b) := by
      refine Deg.select id id id ?_
      rintro (x|x) (y|y) (z|z) <;> rfl
    exact (t.plus ih).before (split _ _) (by simp [credit])

theorem skip (g : Goal F n) (V : β → Raw F) (h : β → ℝ)
    (i : Fin n) (he : 0 ≤ e) :
    convert (g.raw i) (g.live V) (g.payout i) (g.value h) e :=
  unary _ (.inr i) (fun m => ⟨m,le_add_of_nonneg_right he,ThinMatmul.Border.Deg.refl _⟩)

theorem step [Infinite F] (q : g.pays V h d) (states : List α)
    (inside : ∀ x, 0 < f x → x ∈ states)
    (work : ∀ x, 0 < f x → convert (U x) (g.live V) (f x) (g.value h) e)
    (he : 0 ≤ e) (hc : d + (states.length+n:ℕ)*e ≤ c) : g.pays U f c := by
  let l : List (α ⊕ Fin n) := states.map Sum.inl ++ (List.finRange n).map Sum.inr
  have eq : l.length = states.length+n := by simp [l]
  have inc (x : α ⊕ Fin n) (hx : 0 < g.value f x) : x ∈ l := by
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,inside i hx,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have loop (x : α ⊕ Fin n) (hx : 0 < g.value f x) :
      convert (g.live U x) (g.live V) (g.value f x) (g.value h) e := by
    cases x with
    | inl x => exact work x hx
    | inr i => exact g.skip V h i he
  intro xs
  obtain ⟨ys,hv,ds⟩ := pool l loop he xs (fun x _ => inc x)
  rw [eq] at hv
  exact (q ys).before (ofThin_deg ds) (by linarith)

theorem start [Infinite F] (q : g.pays U f d) (x : α) (m : ℕ) :
    returns g.target g.payout (batch m (ofThin (U x))) (m*f x - d) := by
  have t := q (List.replicate m (.inl x))
  rw [same] at t
  exact t.before (ofThin_deg (Stock.spread ..)) le_rfl

theorem finish {i : Fin n} {m : ℕ} {A : Raw F} (v : ℝ)
    (hp : 0 ≤ g.payout i) (pv : m*v ≤ g.payout i) (hv : 0 < m)
    (pay : ThinMatmul.Border.Deg (copies m A) (g.raw i))
    (he : g.payout i ≤ e) (V : β → Raw F) (h : β → ℝ) :
    convert A (g.live V) v (g.value h) e := by
  apply unary _ (.inr i)
  intro a
  have q : a < (a/m+1)*m := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
  refine ⟨a/m,?_,?_⟩
  · have hq : (a:ℝ) ≤ (a/m+1:ℕ)* (m:ℝ) := by exact_mod_cast q.le
    change (a:ℝ)*v ≤ (a/m:ℕ)*g.payout i + e
    by_cases hl : 0 ≤ v
    · rw [Nat.cast_add,Nat.cast_one] at hq
      linarith only [mul_le_mul_of_nonneg_right hq hl,he,
        mul_le_mul_of_nonneg_left pv (show 0 ≤ (↑(a/m):ℝ)+1 by positivity)]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hl))
      (add_nonneg (mul_nonneg (by positivity) hp) (hp.trans he))
  exact (copy_le _ (Nat.div_mul_le_self a m)).trans
    (((ThinMatmul.Border.diag_prod _ _ _).keep _).trans
      ((ThinMatmul.Border.Deg.assoc ..).trans (independently _ pay)))

end Goal
end BorderRank.Tracking
