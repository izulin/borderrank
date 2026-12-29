import BorderRank.SteeringLoss

/-! A finite phase schedule including every change of scale. -/
noncomputable section
namespace BorderRank.Steering.Clock
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

structure Route (n k₀ : ℕ) where
  N : ℕ
  k : ℕ → ℕ
  u : ℕ → ℕ
  start : u 0 = n
  stop : u N = R k₀
  endStage : k N = k₀
  low : ∀ j ≤ N, k₀ ≤ k j
  top : ∀ j < N, u j ≤ 4*R (k j)
  base : ∀ j < N, R (k j) ≤ u (j+1)
  span : ∀ j < N, u (j+1) + duration (k j) ≤ u j ∧ u j ≤ u (j+1) + 2*duration (k j)
  next : ∀ j < N, k (j+1) = k j ∨ (k (j+1)+1 = k j ∧ u (j+1) = R (k j))

variable {n k₀ k v : ℕ}

def stopAt (k₀ : ℕ) : Route (R k₀) k₀ :=
  ⟨0,fun _ => k₀,fun _ => R k₀,rfl,rfl,rfl,fun _ _ => le_rfl,
    by intros; omega,by intros; omega,by intros; omega,by intros; omega⟩

def Route.prepend (p : Route v k₀) (low : k₀ ≤ k) (hi : n ≤ 4*R k)
    (lo : R k ≤ v) (a : v + duration k ≤ n) (b : n ≤ v + 2*duration k)
    (e : p.k 0 = k ∨ (p.k 0+1=k ∧ v=R k)) : Route n k₀ where
  N := p.N + 1
  k := fun j => Nat.casesOn j k p.k
  u := fun j => Nat.casesOn j n p.u
  start := rfl
  stop := p.stop
  endStage := p.endStage
  low := by rintro (_|j) h; exact low; exact p.low j (by omega)
  top := by rintro (_|j) h; exact hi; exact p.top j (by omega)
  base := by
    rintro (_|j) h
    · exact lo.trans p.start.ge
    exact p.base j (by omega)
  span := by
    rintro (_|j) h
    · change p.u 0 + duration k ≤ n ∧ n ≤ p.u 0 + 2*duration k
      rw [p.start]; exact ⟨a,b⟩
    exact p.span j (by omega)
  next := by
    rintro (_|j) h
    · change p.k 0 = k ∨ (p.k 0 + 1 = k ∧ p.u 0 = R k)
      rwa [p.start]
    exact p.next j (by omega)

theorem dur_le (k : ℕ) : duration k ≤ R k :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem from_stage (hk : k₀ ≤ k) (hl : R k + duration k ≤ n) (hu : n ≤ 4*R k) :
    ∃ p : Route n k₀, p.k 0 = k ∧ 0 < p.N := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have d : 0 < duration k := by unfold duration; positivity
    by_cases short : n ≤ R k + 2*duration k
    · by_cases h : k=k₀
      · subst k
        exact ⟨(stopAt k₀).prepend hk hu le_rfl hl short (.inl rfl),rfl,Nat.succ_pos _⟩
      have t : R k = 2*R (k-1) := by
        unfold R
        rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      obtain ⟨q,e,_⟩ := ih (R k) (by omega) (k := k-1) (by omega)
        (by have := dur_le (k-1); omega) (by omega)
      exact ⟨q.prepend hk hu le_rfl hl short (.inr ⟨by omega,rfl⟩),rfl,Nat.succ_pos _⟩
    obtain ⟨q,e,_⟩ := ih (n-duration k) (by omega) hk (by omega) (by omega)
    exact ⟨q.prepend hk hu (by omega) (by omega) (by omega) (.inl e),rfl,Nat.succ_pos _⟩

theorem route (h : 2*R k₀ ≤ n) :
    ∃ p : Route n k₀, 2*R (p.k 0) ≤ n ∧ 0 < p.N := by
  let k := Nat.log 2 n - 1
  have hl : k₀+1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_succ']; exact h)
  have eq : k+1 = Nat.log 2 n := by unfold k; omega
  have e : 2*R k ≤ n := by
    unfold R
    rw [← pow_succ',eq]
    have a : 0 < R k₀ := by unfold R; positivity
    exact Nat.pow_log_le_self 2 (by omega)
  have a : n ≤ 4*R k := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [← eq, pow_succ', pow_succ'] at t
    unfold R
    omega
  obtain ⟨p,b,t⟩ := from_stage (show k₀ ≤ k by omega) (by have := dur_le k; omega) a
  exact ⟨p,by rwa [b],t⟩

namespace Route
variable (p : Route n k₀) {j : ℕ}

def first (j : ℕ) := n - p.u j
def r (j : ℕ) := root (p.u j)

theorem dec (h : j < p.N) : p.u (j+1) < p.u j := by
  have := (p.span _ h).1
  have hd : 0 < duration (p.k j) := by unfold duration; positivity
  omega

theorem upper (h : j ≤ p.N) : p.u j ≤ n := by
  induction j with
  | zero => exact p.start.le
  | succ j ih => exact (p.dec (by omega)).le.trans (ih (by omega))

theorem sum (h : j ≤ p.N) : p.first j + p.u j = n := Nat.sub_add_cancel (p.upper h)

theorem step (h₀ : 200 ≤ k₀) (h : j < p.N) :
    Phase.Step 64 (p.r j) (p.r (j+1)) :=
  phase (h₀.trans (p.low _ h.le)) (p.top _ h) (p.base _ h) (p.span _ h).1 (p.span _ h).2

end Route
end BorderRank.Steering.Clock
