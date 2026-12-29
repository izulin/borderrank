import BorderRank.Phi
import BorderRank.Thin

/-! Appendix B. One shared map suffices for two price inequalities. -/
namespace BorderRank
noncomputable section
open Tripod Polynomial
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] {h : Arms} {I J : Format}

def opposite (h : Arms) (i : Fin 3) : ℝ :=
  if i = 0 then h.Y + h.Z else if i = 1 then h.X + h.Z else h.X + h.Y

theorem opposite_pos (h : Arms) (i : Fin 3) : 0 < opposite h i := by
  have := h.Xpos
  have := h.Ypos
  have := h.Zpos
  unfold opposite
  split_ifs <;> positivity

structure Place (I J : Format) where
  x : I.X ↪ J.X
  y : I.Y ↪ J.Y
  z : I.Z ↪ J.Z

def Place.maps (E : Place I J) (K : Type u) [Field K] : Maps K I J :=
  ⟨fun i a => point i (E.x a), fun j b => point j (E.y b), fun k c => point k (E.z c)⟩

def Separate (i : Fin 3) {L : Format} (E : Place I L) (F : Place J L) : Prop :=
  (i ≠ 0 → ∀ a b, E.x a ≠ F.x b) ∧
  (i ≠ 1 → ∀ a b, E.y a ≠ F.y b) ∧
  (i ≠ 2 → ∀ a b, E.z a ≠ F.z b)

def combine {L : Format} (E : Place I L) (F : Place J L)
    (x : Coeff K I) (y : Coeff K J) : Tensor K :=
  ⟨L,(E.maps K).act x + (F.maps K).act y⟩

/-- Literature input, Li's semidirect sum inequality in price form. -/
def Contact.Li (s : Contact K h) (i : Fin 3) : Prop :=
  ∀ {I J L : Format} (E : Place I L) (F : Place J L), Separate i E F →
    ∀ x : Coeff K I, ∀ y : Coeff K J,
      s.f ⟨I,x⟩ ^ (1 / opposite h i) + s.f ⟨J,y⟩ ^ (1 / opposite h i) ≤
      s.f (combine E F x y) ^ (1 / opposite h i)

def atParam (x : Coeff K[X] I) (t : K) : Coeff K I :=
  fun a b c => eval t (x a b c)

/-- Two polynomial families sharing one map. At 0 we prescribe the first
child, at 1 the second. At every parameter their sum is a degeneration. -/
def Joint (i : Fin 3) (D A B : Tensor K) (b x y : Fin 3 → ℕ) : Prop :=
  ∀ m : Maps K A.shape (box x), ∀ n : Maps K B.shape (box y),
    ∃ (E : Place (box x) (box b)) (F : Place (box y) (box b))
      (u : Coeff K[X] (box x)) (v : Coeff K[X] (box y)), Separate i E F ∧
      atParam u 0 = m.act A.val ∧ atParam v 1 = n.act B.val ∧
      ∀ t, D ⊵ combine E F (atParam u t) (atParam v t)

/-- A strict inequality at one parameter is certified by the nonvanishing
of a univariate polynomial. -/
theorem witness {P : Coeff K I → Prop} (hp : Closed I P)
    (u : Coeff K[X] I) (t : K) (ht : ¬ P (atParam u t)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ v, P (atParam u v) → eval v p = 0 := by
  have h : ¬ ∀ q, Test K I q → (∀ w, P w → q w = 0) → q (atParam u t) = 0 :=
    fun a => ht (hp _ a)
  push Not at h
  obtain ⟨q,hq,hzero,hne⟩ := h
  obtain ⟨p,hp'⟩ := hq.curve u
  refine ⟨p,?_,fun v hv => (hp' v).trans (hzero _ hv)⟩
  intro e
  exact hne ((hp' t).symm.trans (by rw [e, eval_zero]))

theorem joint_open [Infinite K] {P : Coeff K I → Prop} {Q : Coeff K J → Prop}
    (hp : Closed I P) (hq : Closed J Q) (u : Coeff K[X] I) (v : Coeff K[X] J)
    (hu : ¬ P (atParam u 0)) (hv : ¬ Q (atParam v 1)) :
    ∃ t : K, ¬ P (atParam u t) ∧ ¬ Q (atParam v t) := by
  obtain ⟨p,pne,hp'⟩ := witness hp u 0 hu
  obtain ⟨q,qne,hq'⟩ := witness hq v 1 hv
  by_contra! hh
  apply mul_ne_zero pne qne
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_zero]
  by_cases hs : P (atParam u t)
  · rw [hp' _ hs,zero_mul]
  rw [hq' _ (hh t hs),mul_zero]

namespace Contact
variable (s : Contact K h)

theorem closed_power (I : Format) {p : ℝ} (hp : 0 < p) (a : ℝ) :
    Closed I (fun x => s.f ⟨I,x⟩ ^ p ≤ a) := by
  by_cases ha : 0 ≤ a
  · have e (x : Coeff K I) : s.f ⟨I,x⟩ ^ p ≤ a ↔ s.f ⟨I,x⟩ ≤ a^p⁻¹ := by
      rw [← Real.rpow_le_rpow_iff (s.nonneg _) (Real.rpow_nonneg ha _) hp,
        Real.rpow_inv_rpow ha hp.ne']
    simp_rw [e]
    exact s.closed I _
  intro x hx
  have hzero := hx _ (.const 1) fun y hy =>
    (ha ((Real.rpow_nonneg (s.nonneg ⟨I,y⟩) p).trans hy)).elim
  exact (one_ne_zero hzero).elim

private theorem extend_phi (D : Tensor K) (b : Fin 3 → ℕ) {p a : ℝ} (hp : 0 < p)
    (hm : ∀ m : Maps K D.shape (box b), s.f (D.image m)^p ≤ a) :
    s.phi D b ^ p ≤ a := by
  have ha := (Real.rpow_nonneg (s.nonneg _) p).trans (hm (nullMap K _ _))
  rw [← Real.rpow_inv_rpow ha hp.ne',
    Real.rpow_le_rpow_iff (s.phi_nonneg _ _) (Real.rpow_nonneg ha _) hp]
  apply csSup_le (s.prices_ne D (box b))
  rintro _ ⟨m,rfl⟩
  exact (Real.rpow_le_rpow_iff (s.nonneg _) (Real.rpow_nonneg ha _) hp).mp
    (by rw [Real.rpow_inv_rpow ha hp.ne']; exact hm m)

theorem phi_child [Infinite K] {i : Fin 3} (li : s.Li i)
    {D A B : Tensor K} {b x y : Fin 3 → ℕ} (step : Joint i D A B b x y) :
    s.phi A x ^ (1 / opposite h i) + s.phi B y ^ (1 / opposite h i) ≤
      s.phi D b ^ (1 / opposite h i) := by
  let p := 1 / opposite h i
  have hp : 0 < p := one_div_pos.mpr (opposite_pos _ _)
  apply le_sub_iff_add_le.mp
  apply s.extend_phi A x hp
  intro m
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le'.mp
  apply s.extend_phi B y hp
  intro n
  apply le_sub_iff_add_le'.mpr
  obtain ⟨E,F,u,v,sep,u0,v1,d⟩ := step m n
  by_contra! hn
  let a := s.f (A.image m)^p
  let c := s.f (B.image n)^p
  let r := s.phi D b ^ p
  change r < a+c at hn
  have hu : ¬ s.f ⟨box x,atParam u 0⟩^p ≤ a-(a+c-r)/2 := by
    rw [u0]; change ¬ a ≤ _; linarith
  have hv : ¬ s.f ⟨box y,atParam v 1⟩^p ≤ c-(a+c-r)/2 := by
    rw [v1]; change ¬ c ≤ _; linarith
  obtain ⟨t,h1,h2⟩ := joint_open (s.closed_power _ hp _) (s.closed_power _ hp _) u v hu hv
  have hc : s.f ⟨box x,atParam u t⟩^p + s.f ⟨box y,atParam v t⟩^p ≤ r :=
    (li E F sep _ _).trans (Real.rpow_le_rpow (s.nonneg _) (s.deg_le_phi (b := b) (d t)) hp.le)
  linarith [lt_of_not_ge h1,lt_of_not_ge h2]

end Contact
end
end BorderRank
