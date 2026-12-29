import BorderRank.SteeringReserve

/-! Prepare a reader for a halving by doubling, then pay for its moves. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real
universe u
variable {F : Type u} [Field F] {G : Goal F} {J : Job}
    {d k j u n : ℕ} {A : Frame d k}

def twice (A : Frame d k) : Frame d k :=
  ⟨2*A.a,A.i,A.H,2*A.K,A.σ⟩

theorem twice_pay (h : 1 ≤ A.a) (cov : (A.layer J).Covered G.C)
    (p : proves G A.twice J) : proves G A J := by
  have step : Layer.DoubleConditions (A.layer J) (A.twice.layer J) := by
    refine ⟨rfl,rfl,rfl,?_,le_rfl,?_⟩
    · change (d:ℝ)-A.σ-log ((2*A.a:ℕ):ℝ) ≤ (d:ℝ)-A.σ-log A.a-log 2
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
      exact le_of_eq (by ring)
    exact fun x _ => ⟨x,rfl,fun _ => le_rfl,rfl,le_rfl⟩
  exact free cov step.work rfl p

theorem promote {A : Frame d k} (h : A.Valid j u) (cov : (A.layer J).Covered G.C)
    (next : ∀ B : Frame d k, B.Valid j u → 2*D d k j^30 ≤ B.a →
      B.σ = A.σ → proves G B J) : proves G A J := by
  by_cases ready : 2*D d k j^30 ≤ A.a
  · exact next A h ready rfl
  have hp := h.lo
  apply twice_pay hp cov
  have s : A.twice.Valid j u :=
    ⟨h.sizes.double,h.moves,by change 1 ≤ 2*A.a;omega,
      by change 2*A.a ≤ _;omega,h.charge⟩
  exact promote (A:=A.twice) s cov next
termination_by 2*D d k j^30-A.a
decreasing_by simp only [twice];omega

theorem prepare (h : A.Valid j (u+1)) (ready : 2*D d k j^30 ≤ A.a)
    (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k)
    (hu : u+1 ≤ 4*Clock.R k) (hl : Clock.R k ≤ u) :
    A.Middle j u (Clock.mesh (D d k j)) := by
  refine ⟨h.sizes,?_,ready,h.hi,(add_le_add (add_le_add h.charge le_rfl) le_rfl).trans
    (cap_step hd hr hu)⟩
  have m := (Clock.mesh_le (D_min (j:=j) hd hr)).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left D_hi 6))
  have h' := h.moves
  rw [show u+1-Clock.R k = u-Clock.R k+1 by omega,add_mul,one_mul] at h'
  omega

theorem wire_lower (h : A.σ ≤ ceiling) (hu : A.a ≤ 4*n^30)
    (ha : 1 ≤ A.a) (hp : 1 ≤ n) :
    (d:ℝ)-(ceiling+log 4)-30*log n ≤ A.width := by
  have h' := log_le_log (by positivity : (0:ℝ) < A.a)
    (by exact_mod_cast hu : (A.a:ℝ) ≤ 4*(n:ℝ)^30)
  rw [log_mul (by positivity) (by positivity),log_pow] at h'
  norm_num at h'
  unfold width
  linarith

theorem move_room (h : A.Middle j u (n+1)) (hr : 32 ≤ Clock.R k) :
    10*D d k j^30 ≤ A.H ∧ D d k j^30*(A.H+(D d k j^30)^2) ≤ A.K := by
  have := h.moves
  exact h.sizes.room hr D_hi (by omega) h.lo

theorem move_paid [Infinite F] {p r : ℕ} {J' : Job} (h : A.Middle j u (n+1))
    (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) (hp : p+2 ≤ 4*D d k j^6)
    (cov : (A.layer J).Covered G.C)
    (step : ∀ x, J.live x → 0 < J.chance x → ∃ (a : Move) (z : Bool → Live),
      (∀ i, 0 < J.len x.1 i) ∧ (p+2)*r=size (J.len x.1) ∧
      (∀ q i, J.len x.1 i = J'.len (z q).1 i + if i=a.target then r else 0) ∧
      (∀ i, D d k j^110 ≤ actual A.width x.2 i) ∧
      a.θ = 1/((p:ℝ)+2) ∧ (∀ q, Follows a x.2 q (z q).2) ∧
      (∀ q, J'.live (z q)) ∧
      J.chance x ≤ (1-a.θ)*J'.chance (z false)+a.θ*J'.chance (z true))
    (pay : proves G (A.advance j) J') : proves G A J := by
  have lo := D_min (j:=j) hd hr
  have hσ := cost_le (by omega : 1 ≤ D d k j) D_hi (by decide : 24 ≤ 816)
  refine consume (.step (p:=p) (r:=r) (D:=D d k j) ?_) cov
    (add_le_add le_rfl hσ) ((h.next hd hr).limit) pay
  obtain ⟨h₁,h₂⟩ := move_room h hr
  refine ⟨lo,D_hi,hp,h₁,h₂,rfl,rfl,rfl,?_,le_rfl,?_⟩
  · change (A.advance j).width ≤ A.width-debit (D d k j)
    simp only [width,advance]
    linarith
  intro x hx
  obtain ⟨hu,hv⟩ := has hx
  obtain ⟨a,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := step x hu hv
  refine ⟨a,z,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  rw [live hu,live (h₇ _),live (h₇ _)]
  exact h₈

end BorderRank.Steering.Frame
