import BorderRank.SteeringMartingaleWire
import BorderRank.SteeringMartingaleSchedule

/-!
# Joint survival over halving and phase tests

The successive targets in a phase can depend on the state at its
entrance. A halving kernel may include deterministic rounding. The
backward continuation value lies in [0,1] and vanishes immediately
upon deletion. Its terminal value is one only on accepted states.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Real Finset
open scoped Classical

abbrev Kernel := ℕ → List Move → Position → Law Position
abbrev Lists := List (List Move)

def evolve (K : Kernel) : ℕ → Lists → Position → Law Position
  | _,[],x => .pure x
  | j,a::as,x => (K j a x).bind (evolve K (j+1) as)

def screen (K : Kernel) (κ : ℝ) (d : ℕ) : ℕ → Lists → (Position → ℝ) → Position → ℝ
  | _,[],f,x => f x
  | j,a::as,f,x => if wireTest κ d j x then
      (K j a x).expect (screen K κ d (j+1) as f) else 0

structure Schedule where
  K : Kernel
  κ : ℝ
  d : ℕ
  first : ℕ → ℕ
  plan : ℕ → Position → Lists
  accept : ℕ → Position → Prop

def value (S : Schedule) : ℕ → ℕ → Position → ℝ
  | 0,j,x => if S.accept j x ∧ wireTest S.κ S.d (S.first j) x then 1 else 0
  | n+1,j,x => if S.accept j x then screen S.K S.κ S.d (S.first j) (S.plan j x)
      (value S n (j+1)) x else 0

variable {S : Schedule} {K : Kernel} {κ : ℝ} {d j : ℕ}
  {as : Lists} {f g : Position → ℝ}

theorem probability {α : Type*} {f : α → ℝ} (μ : Law α) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ μ.expect f ∧ μ.expect f ≤ 1 :=
  ⟨μ.nonneg (fun x => (hf x).1),(μ.mono (g := fun _ => 1) (fun x => (hf x).2)).trans
    (μ.expect_const _).le⟩

theorem screen_prob (K : Kernel) (κ : ℝ) (d j : ℕ) (as : Lists)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Position) :
    0 ≤ screen K κ d j as f x ∧ screen K κ d j as f x ≤ 1 := by
  induction as generalizing j x with
  | nil => exact hf x
  | cons a as ih =>
    rw [screen]
    split
    · exact probability _ (ih _)
    · exact ⟨le_rfl,zero_le_one⟩

theorem value_prob (S : Schedule) (n j : ℕ) (x : Position) :
    0 ≤ value S n j x ∧ value S n j x ≤ 1 := by
  induction n generalizing j x with
  | zero => rw [value];split <;> norm_num
  | succ n ih =>
    rw [value]
    split
    · exact screen_prob _ _ _ _ _ (ih _) x
    · exact ⟨le_rfl,zero_le_one⟩

theorem screen_step (a : List Move) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Position) :
    screen K κ d j (a::as) f x ≤ (K j a x).expect (screen K κ d (j+1) as f) := by
  rw [screen]
  split
  · exact le_rfl
  · exact (K j a x).nonneg (fun y => (screen_prob _ _ _ _ _ hf y).1)

theorem value_step (S : Schedule) (n j : ℕ) (x : Position) :
    value S (n+1) j x ≤ screen S.K S.κ S.d (S.first j) (S.plan j x)
      (value S n (j+1)) x := by
  rw [value]
  split
  · exact le_rfl
  · exact (screen_prob _ _ _ _ _ (value_prob S n _) x).1

/-- One supermartingale condition per halving on its actual kernel. -/
def Wire (K : Kernel) (κ : ℝ) (d : ℕ) : ℕ → Lists → Prop
  | _,[] => True
  | j,a::as => (∀ x, (K j a x).expect (wireCharge κ d (j+1)) ≤ wireCharge κ d j x)
      ∧ Wire K κ d (j+1) as

theorem screen_bound (hκ : 0 ≤ κ) (hw : Wire K κ d j as)
    (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (hfg : ∀ x, g x - wireCharge κ d (j+as.length) x ≤ f x) (x : Position) :
    (evolve K j as x).expect g - wireCharge κ d j x ≤ screen K κ d j as f x := by
  induction as generalizing j x with
  | nil => exact hfg x
  | cons a as ih =>
    have hlast : j+(a::as).length = j+1+as.length := by simp;omega
    rw [hlast] at hfg
    rw [screen]
    split
    · rw [evolve,Law.expect_bind]
      have hv := (K j a x).mono (fun y => ih hw.2 hfg y)
      rw [Law.expect_sub] at hv
      exact le_trans (sub_le_sub_left (hw.1 x) _) hv
    · rename_i h
      have hv := ((evolve K j (a::as) x).mono (g := fun _ => 1) hg).trans
        (Law.expect_const _ _).le
      exact sub_nonpos.mpr (hv.trans (wire_bad hκ h))

/-- The loss terms from all phase and wire tests are added only once. -/
theorem lower {V : ℕ → Position → ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hκ : 0 ≤ S.κ) (hc : ∀ j < N, 0 ≤ c j)
    (hv : ∀ j ≤ N, ∀ x, 0 ≤ V j x)
    (hbad : ∀ j ≤ N, ∀ x, ¬S.accept j x → 1 ≤ V j x)
    (hl : ∀ j < N, ∀ x, S.accept j x → S.first j + (S.plan j x).length = S.first (j+1))
    (hw : ∀ j < N, ∀ x, S.accept j x → Wire S.K S.κ S.d (S.first j) (S.plan j x))
    (hs : ∀ j < N, ∀ x, S.accept j x →
      (evolve S.K (S.first j) (S.plan j x) x).expect (V (j+1)) ≤ V j x + c j)
    {n j : ℕ} (ht : j+n = N) (x : Position) :
    1 - V j x - (∑ i ∈ Ico j N, c i) - wireCharge S.κ S.d (S.first j) x ≤ value S n j x := by
  have hj : j ≤ N := by omega
  have hn : 0 ≤ wireCharge S.κ S.d (S.first j) x := sum_nonneg (fun _ _ => by positivity)
  induction n generalizing j x with
  | zero =>
    have he : j = N := by omega
    rw [he,Ico_self,sum_empty,value]
    split
    · rw [he] at hn
      linarith [hv N le_rfl x]
    · rename_i h
      rw [he] at hn
      by_cases ha : S.accept N x
      · have hw := wire_bad hκ (show ¬wireTest S.κ S.d (S.first N) x from fun hw => h ⟨ha,hw⟩)
        linarith [hv N le_rfl x]
      · linarith [hbad N le_rfl x ha]
  | succ n ih =>
    have hj' : j < N := by omega
    rw [value]
    split
    · rename_i hx
      let t := ∑ i ∈ Ico (j+1) N, c i
      have hnn : 0 ≤ t := sum_nonneg fun i hi => hc i (mem_Ico.mp hi).2
      let g := fun y => 1 - V (j+1) y - t
      have hg (y : Position) : g y ≤ 1 := by
        unfold g
        linarith [hv (j+1) hj' y]
      have hfg (y : Position) :
          g y - wireCharge S.κ S.d (S.first j + (S.plan j x).length) y ≤ value S n (j+1) y := by
        rw [hl j hj' x hx]
        exact ih (by omega) y hj' (sum_nonneg (fun _ _ => by positivity))
      apply le_trans _ (screen_bound hκ (hw j hj' x hx) (value_prob _ _ _) hg hfg x)
      unfold g t
      rw [Law.expect_sub,Law.expect_sub,Law.expect_const,Law.expect_const,
        sum_eq_sum_Ico_succ_bot hj']
      linarith [hs j hj' x hx]
    · rename_i hx
      have hnn : 0 ≤ ∑ i ∈ Ico j N, c i := sum_nonneg fun i hi => hc i (mem_Ico.mp hi).2
      linarith [hbad j hj x hx]

end BorderRank.Steering.GoodPath
