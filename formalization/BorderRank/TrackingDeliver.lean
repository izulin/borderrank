import BorderRank.TrackingBills

/-! From an optimal stopping rule to a tensor schedule. All targets
share the same auxiliary square product. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {γ P Q : ℝ} {D d N : ℕ} {s : Terrain} {t : ℤ}
    {F : Type u} [Field F] {g : Goal F N}

structure Invoice (s : Terrain) (t : ℤ) (D : ℕ) (P : ℝ) (g : Goal F N) : Prop where
  covers : ∀ i < s.N, 0 < s.score i → ∃ j W, Residual s i t W ∧
    g.raw j = target F (cargo s.k W D) ∧ 0 ≤ g.payout j ∧
    s.score i = g.payout j*exp (P-dot (prices s.g.z) W)
  time : ∀ i < s.N, s.fee i + s.p*s.toll t ≤ s.A.L*log 2

theorem finalCost_pos (hp : 1 ≤ Q) (d : ℕ) : 0 < finalCost Q d := by
  unfold finalCost
  positivity

theorem Invoice.paid (a : Invoice s t D P g) (e : Tape s.A D)
    (p : 1/2 < γ) (q : γ ≤ 1) (eq : s.g = direction p q)
    (hi : (γ-1/2)*s.k ≤ 2) (big : (d:ℝ) ≤ s.k)
    (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2)) (hD : finalCost Q d ≤ D) :
    payable s.A D (supply s.A D P (finalCost Q d)) g (s.award d t) := by
  intro n hn x hx pv
  rcases s.optimal d t n x with v|⟨i,h,v⟩
  · exact False.elim (pv.ne' v)
  obtain ⟨j,W,u,r,pi,f⟩ := a.covers i h.score (pv.trans_eq v)
  obtain ⟨m,pm,fee',hw,rank⟩ := h.complete u p q eq hi big hp thin
  have b : (m:ℝ) ≤ finalCost Q d * exp (dot (prices s.g.z) W - n*log 2) := by
    refine fee'.trans_eq ?_
    rw [finalCost,mul_assoc (2*Q),← exp_add,u.amount,Terrain.due,add_comm (s.fee i+_ - _)]
  have hm := Nat.mul_le_mul_right s.A.r hn
  rw [initial,Arena.value,v]
  exact Action.stop (e.cash s.A.base hm hx _) r rank (e.loaded hm hx hw)
    (pay_bill e hn (finalCost_pos hp d) pi f pm b _ _)
    (payout e (finalCost_pos hp d) hD (f.symm.le.trans (s.bounded i).2)
      (u.amount.le.trans (a.time i h.score)))

theorem Invoice.deliver (a : Invoice s t D P g) (e : Tape s.A D) (hN : N ≤ D)
    (p : 1/2 < γ) (q : γ ≤ 1) (eq : s.g = direction p q)
    (hi : (γ-1/2)*s.k ≤ 2) (big : (d:ℝ) ≤ s.k)
    (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2)) (hD : finalCost Q d ≤ D) :
    let G := supply s.A D P (finalCost Q d)
    ∃ l y, initial s.A D G (s.award d t) (2*d) 0 origin ∈ l ∧ Schedule g l y ∧
      y ≤ (D:ℝ)^charges (2*d) * fee D G :=
  e.start (supply_pos e P (finalCost_pos hp d)).le (s.bounded_award d t) hN
    (a.paid e p q eq hi big hp thin hD) _

end BorderRank.Tracking
