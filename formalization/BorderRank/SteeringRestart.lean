import BorderRank.SteeringReset
import BorderRank.SteeringMartingaleBuild

/-! Phase exits. Same-scale exits only relabel the entrance state.
A dyadic exit first changes scale and then installs the new entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 3000
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real
universe u
variable {F : Type u} [Field F] {G : Goal F}
    {d k m j C : ℕ} {A : Frame d k} {O : Origin m C} {κ : ℝ}
    {f : Payoff} {a b : Sizes}

def beginJob (O : Origin m C) (a : Sizes) (f : Payoff) : Job where
  len _ := a
  live x := x.1=x.2 ∧ O.legal x.2
  chance x := f.f x.2
  prob _ _ := f.prob _

theorem exit_cov (hc : G.C=C+8) (hm : Clock.R m ≤ Clock.R k)
    (hf : ∀ x, 0 < f.f x → O.accept x) :
    (A.layer (exitJob k a f)).Covered G.C := by
  refine ⟨O.c,O.c,?_⟩
  intro x hx
  obtain ⟨hx,hp⟩ := has hx
  have h₁ : x.1=x.2 := hx.1
  rw [h₁,hc,and_self]
  intro i
  refine ⟨lattice.finer hx.2.1 i,(O.near x.2 (hf _ hp) i).trans ?_⟩
  change _ ≤ ((C+8:ℕ):ℝ) * ((2*Clock.R k:ℕ):ℝ)
  exact mul_le_mul (by exact_mod_cast (Nat.le_add_right C 8))
    (by exact_mod_cast (by omega : Clock.R m ≤ 2*Clock.R k)) (by positivity) (by positivity)

theorem begin_cov {O : Origin k C} (hc : G.C=C+8) :
    (A.layer (beginJob O a f)).Covered G.C := by
  apply encloses (c:=O.c) (c':=O.c)
  intro x hx
  rw [hc,show x.1=x.2 from hx.1]
  exact ⟨Origin.legal.covered hx.2,Origin.legal.covered hx.2⟩

theorem stay {O : Origin k C} (hc : G.C=C+8)
    (hf : ∀ x, 0 < f.f x → O.accept x) (eq : a=b) (pay : proves G A (beginJob O b f)) :
    proves G A (exitJob k a f) := by
  apply relabel (exit_cov hc le_rfl hf) _ pay
  exact fun x hx hp => ⟨x,⟨hx.1,hf _ hp,lattice.finer hx.2.1,hx.2.2⟩,eq.symm,rfl,le_rfl⟩

def ratio (A : Frame d k) := (A.a:ℝ)/(Clock.R k:ℝ)^30

theorem ratio_balanced (hr : 0 < Clock.R k)
    (lo : 2*Clock.R k^30 ≤ A.a) (hi : A.a ≤ 4*Clock.R k^30) :
    2 ≤ A.ratio ∧ A.ratio ≤ 4 := by
  unfold ratio
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast lo),
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem ratio_eq (A : Frame d k) :
    A.ratio*(Clock.R k:ℝ)^230 = A.a*(Clock.R k:ℝ)^200 := by
  have hr : 0 < Clock.R k := by unfold Clock.R;positivity
  unfold ratio
  field_simp

theorem reset_sizes {A : Frame d (k+1)} (hk : 200 ≤ k)
    (lo : 2*Clock.R (k+1)^30 ≤ A.a) (hi : A.a ≤ 4*Clock.R (k+1)^30) :
    Resize.near (Clock.R (k+1)) (((Clock.R k^200 + 2*2^2200:ℕ):ℝ))
      (((Clock.R (k+1):ℝ)/2)^200) ∧
    Resize.near (Clock.R (k+1)) A.reset.K (A.ratio*((Clock.R (k+1):ℝ)/2)^230) ∧
    A.reset.K+(Clock.R k^200 + 2*2^2200) ≤ Clock.R (k+1)^240 := by
  have hr : 2^200 ≤ Clock.R k := Nat.pow_le_pow_right (by decide) hk
  have hr' : 0 < Clock.R k := by unfold Clock.R; positivity
  unfold ratio
  rw [R_succ,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [R_succ] at lo hi
  have h := rounded_bounds lo hi
  refine ⟨high_near hr,?_,aux_small hr h.2⟩
  simp only [reset,Nat.cast_mul,Nat.cast_pow]
  rw [show (A.a:ℝ)/(2*Clock.R k:ℝ)^30*(Clock.R k:ℝ)^230 =
      (A.a:ℝ)/2^30*(Clock.R k:ℝ)^200 by field_simp]
  exact rounded_near hr lo

theorem wide_wire (t : Test κ d) (hr : 32 ≤ Clock.R k)
    (hj : Clock.R k ≤ d+j) (h : A.Valid j (Clock.R k))
    {x : Position} (ht : wireTest κ d j x) (hg : ∀ i, 0 ≤ x.gain i) (i : Fin 3) :
    Clock.R k^400 ≤ actual A.width x i := by
  have hi := h.hi
  rw [D,min_eq_right hj] at hi
  have lo := wire_lower (h.charge.trans (cap_max ..)) hi h.lo (by omega)
  exact wire_size_large t.pos t.threshold (by omega) hj (by linarith) ht hg i

theorem restart_with [Infinite F] {A : Frame d (k+1)} {O : Origin k C} (hc : G.C=C+8)
    (t : Test κ d) (hk : 200 ≤ k)
    (hj : Clock.R (k+1) ≤ d+j)
    (h : A.Valid j (Clock.R (k+1)))
    (hs : A.σ + reduction (Clock.R (k+1)) ≤ cap d j (Clock.R (k+1)))
    (crop : ∀ H K, K+H ≤ Clock.R (k+1)^240 → ∀ o : Fin 3, Slack a b o H K (2^2200))
    (hf : ∀ x, 0 < f.f x → O.accept x ∧ wireTest κ d j x)
    (pay : ∀ B : Frame d k, B.Valid j (Clock.R (k+1)) → proves G B (beginJob O b f)) :
    proves G A (exitJob (k+1) a f) := by
  have hR : Clock.R k ≤ Clock.R (k+1) := by rw [R_succ];omega
  have cov := exit_cov (A:=A) (a:=a) hc hR (fun x h => (hf x h).1)
  apply promote h cov
  intro B valid ready eq
  have next := reset_valid hk hj valid ready (by rw [eq]; exact hs)
  have hr : 32 ≤ Clock.R (k+1) := by have := Clock.large hk;omega
  have hp : 1 ≤ Clock.R (k+1) := by omega
  have charge := cost_le hp le_rfl (by decide : 2 ≤ 816)
  refine consume (.reduce (M:=Clock.R k^200+2*2^2200) (Λ:=B.ratio) ?_) cov
    (add_le_add le_rfl charge) (next.charge.trans (cap_max ..)) (pay _ next)
  have upper := valid.hi
  rw [D,min_eq_right hj] at ready upper
  obtain ⟨lo,hi⟩ := ratio_balanced hp ready upper
  obtain ⟨hh,hK⟩ := valid.sizes.exit hr (by have := valid.moves;omega)
  obtain ⟨hh',hK',aux⟩ := reset_sizes hk ready upper
  rw [← ratio_eq] at hK
  refine ⟨R_succ k,Nat.pow_le_pow_right (by decide) (by omega : 200 ≤ k+1),
    lo,hi,hh,hK,hh',hK',?_,reset_wire valid.lo,le_rfl,?_⟩
  · change Clock.R k^200=Clock.R k^200+2*2^2200-2*2^2200
    rw [Nat.add_sub_cancel]
  intro x hx
  obtain ⟨hx,hp'⟩ := has hx
  obtain ⟨acc,w⟩ := hf x.2 hp'
  have hg : (beginJob O b f).live x := by
    refine ⟨hx.1,acc,?_,hx.2.2⟩
    rw [← R_succ]
    exact hx.2.1
  refine ⟨x,fun i => (Nat.pow_le_pow_right hp (by decide : 150 ≤ 400)).trans
    (wide_wire t hr hj valid w hx.2.2 i),crop _ _ aux _,fun _ => le_rfl,rfl,?_⟩
  rw [live hx,live hg]
  exact le_rfl

theorem restart [Infinite F] {A : Frame d (k+1)} {O : Origin k C} (hc : G.C=C+8)
    (t : Test κ d) (hk : 200 ≤ k)
    (hj : Clock.R (k+1) ≤ d+j)
    (h : A.Valid j (Clock.R (k+1)))
    (hs : A.σ + reduction (Clock.R (k+1)) ≤ cap d j (Clock.R (k+1)))
    (ha : GoodPath.Fresh (k+1) (Clock.R (k+1)) a)
    (hb : GoodPath.Narrow k (Clock.R (k+1)) b)
    (hf : ∀ x, 0 < f.f x → O.accept x ∧ wireTest κ d j x)
    (pay : ∀ B : Frame d k, B.Valid j (Clock.R (k+1)) → proves G B (beginJob O b f)) :
    proves G A (exitJob (k+1) a f) := by
  exact restart_with hc t hk hj h hs
    (fun H K haux o => by
      apply Clock.crop hk le_rfl GoodPath.thirds _ ha.2 _ haux
      · intro i
        unfold GoodPath.thirds
        linarith only [GoodPath.R_lower (show 200 ≤ k+1 by omega)]
      intro i
      apply (hb.2 i).trans
      apply le_of_eq
      rw [R_succ,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
      norm_num [GoodPath.thirds]) hf pay

end BorderRank.Steering.Frame
