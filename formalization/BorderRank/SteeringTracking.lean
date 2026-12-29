import BorderRank.SteeringPromote

/-! Support of the finite rounded law within a single halving. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open Real

def lattice (R : ℕ) (x : Position) :=
  ∀ i, ∃ z : ℤ, x.gain i = z / (R:ℝ)^13

def fresh (R : ℕ) (x : Position) :=
  lattice R x ∧ ∀ i, 0 ≤ x.gain i

def cost (κ : ℝ) := wire_threshold κ (ceiling+log 4+1)

structure Test (κ : ℝ) (d : ℕ) : Prop where
  pos : 0 < κ
  large : 10 ≤ d
  threshold : cost κ ≤ d

structure Origin (k C : ℕ) where
  accept : Position → Prop
  c : Triple
  near : ∀ x, accept x → ∀ i, |x.gain i-c i| ≤ C*(Clock.R k:ℝ)

variable {R k d j e n C : ℕ} {κ : ℝ} {x : Position} {O : Origin k C}

theorem lattice.finer (h : lattice R x) : lattice (2*R) x := by
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨z*2^13,?_⟩
  rw [hz,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  push_cast
  rw [show (2:ℝ)^13=8192 by norm_num,mul_comm (z:ℝ),mul_div_mul_left _ _ (by positivity)]

def Origin.legal (O : Origin k C) (x : Position) :=
  O.accept x ∧ fresh (2*Clock.R k) x

def count (d k j : ℕ) := Clock.mesh (D d k j)

theorem count_pos : 1 ≤ count d k j := by
  unfold count Clock.mesh
  exact Nat.one_le_pow _ _ (by decide)

def spent (d k j n : ℕ) := 1-(n:ℝ)/count d k j

theorem spent_none : spent d k j (count d k j) = 0 := by
  have hp := count_pos (d:=d) (k:=k) (j:=j)
  unfold spent;rw [div_self (by positivity),sub_self]

theorem spent_all : spent d k j 0 = 1 := by simp [spent]

theorem spent_step : spent d k j n = spent d k j (n+1) + 1/count d k j := by
  unfold spent;rw [Nat.cast_succ,add_div];ring

theorem spent_le : spent d k j n ≤ 1 :=
  sub_le_self _ (by positivity)

structure At (O : Origin k C) (e : ℕ) (x : Position) : Prop where
  grid : fresh (2*Clock.R k) x
  fine : 0 < e → lattice (Clock.R k) x
  near : ∀ i, |x.gain i-O.c i| ≤ C*(Clock.R k:ℝ)+2*e

structure Inside (O : Origin k C) (κ : ℝ) (d j e n : ℕ) (x : Position) : Prop where
  grid : fresh (2*Clock.R k) x
  fine : n < count d k j → lattice (Clock.R k) x
  near : ∀ i, |x.gain i-O.c i| ≤ C*(Clock.R k:ℝ)+2*(e+spent d k j n)
  wire : d ≤ j → ∀ i, κ*j ≤ x.gain i+spent d k j n

theorem Origin.legal.at_zero (h : O.legal x) : At O 0 x :=
  ⟨h.2,by omega,by simpa using O.near x h.1⟩

theorem At.enter (h : At O e x) (w : wireTest κ d j x) :
    Inside O κ d j e (count d k j) x :=
  ⟨h.grid,by omega,by simpa only [spent_none,add_zero] using h.near,
    by simpa only [spent_none,wireTest,add_zero] using w⟩

theorem Inside.exit (h : Inside O κ d j e 0 x) : At O (e+1) x :=
  ⟨h.grid,fun _ => h.fine count_pos,by simpa only [spent_all,Nat.cast_succ] using h.near⟩

theorem cover {x : Position} (hx : fresh (2*Clock.R k) x)
    {θ : ℝ} (hθ : θ ≤ 4*(Clock.R k:ℝ))
    (h : ∀ i, |x.gain i-O.c i| ≤ C*(Clock.R k:ℝ)+2*θ) :
    Position.grid (2*Clock.R k) (C+8) O.c x := by
  intro i
  refine ⟨hx.1 i, (h i).trans ?_⟩
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Clock.R k)]

theorem Origin.legal.covered (h : O.legal x) :
    Position.grid (2*Clock.R k) (C+8) O.c x :=
  cover h.2 (by positivity : (0:ℝ) ≤ 4*(Clock.R k:ℝ))
    (by simpa using O.near x h.1)

theorem At.covered (h : At O e x) (he : e ≤ 4*Clock.R k) :
    Position.grid (2*Clock.R k) (C+8) O.c x :=
  cover h.grid (by exact_mod_cast he) h.near

theorem Inside.covered (h : Inside O κ d j e n x) (he : e+1 ≤ 4*Clock.R k) :
    Position.grid (2*Clock.R k) (C+8) O.c x :=
  cover h.grid (by
    apply (add_le_add le_rfl spent_le).trans
    exact_mod_cast he) h.near

theorem Inside.width {A : Frame d k} {u : ℕ} (h : Inside O κ d j e n x)
    (t : Test κ d) (m : A.Middle j u n) (hr : 32 ≤ Clock.R k) (i : Fin 3) :
    D d k j^110 ≤ actual A.width x i := by
  have hD := D_min (j:=j) t.large hr
  have hp : 1 ≤ D d k j := by omega
  have ha : 1 ≤ A.a := (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 2*D d k j^30).trans m.lo
  have lo := wire_lower m.limit m.hi ha hp
  let y : Position := ⟨x.out,fun i => x.gain i+1⟩
  have ht : wireTest κ d j y := fun hj i =>
    (h.wire hj i).trans (add_le_add le_rfl spent_le)
  have hg (i : Fin 3) : 0 ≤ y.gain i := add_nonneg (h.grid.2 i) zero_le_one
  have b := wire_size t.pos t.threshold hp D_lo (X:=A.width-1) (by linarith) ht hg i
  change _ ≤ ⌊exp (A.width-1+(x.gain i+1))⌋₊ at b
  rw [show A.width-1+(x.gain i+1) = A.width+x.gain i by ring] at b
  exact (Nat.pow_le_pow_right hp (by decide : 110 ≤ 150)).trans b

def jump (k : ℕ) (x : Position) (a : Move) (q : Bool) :=
  Move.floorPos (1/(Clock.R k:ℝ)^13) (a.advance x q)

theorem follow (k : ℕ) (x : Position) (a : Move) (q : Bool) :
    Follows a x q (jump k x a q) := by
  have hp : 0 < Clock.R k := by unfold Clock.R; positivity
  exact ⟨rfl,fun i => (Move.floorPos_bounds (by positivity) _ i).1⟩

theorem Inside.next (h : Inside O κ d j e (n+1) x)
    (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) (i : Fin 3) (q : Bool) :
    Inside O κ d j e n (jump k x (Targets.act (count d k j-1+n) i) q) := by
  let a := Targets.act (count d k j-1+n) i
  let y := jump k x a q
  let δ := 1/(Clock.R k:ℝ)^13
  have hp := count_pos (d:=d) (k:=k) (j:=j)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : 0 < (count d k j:ℝ) := by positivity
  have ht : a.time ≤ 1/(count d k j:ℝ) := by
    apply (Targets.time_le _ _).trans
    apply one_div_le_one_div_of_le hc
    exact_mod_cast (by omega : count d k j ≤ count d k j-1+n+1)
  have he : δ ≤ 1/(count d k j:ℝ) := by
    apply one_div_le_one_div_of_le hc
    have z := (Clock.mesh_le (D_min (j:=j) hd hr)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left D_hi 6))
    have b : 2*Clock.R k^6 ≤ Clock.R k^7 := by
      rw [pow_succ' _ 6];exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (z.trans (b.trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ Clock.R k) (by decide : 7 ≤ 13))))
  have fine : lattice (Clock.R k) y := by
    intro l
    refine ⟨⌊(a.advance x q).gain l/δ⌋,?_⟩
    exact one_div_mul_eq_div _ _
  have pos (l : Fin 3) : 0 ≤ y.gain l := by
    have h' := (h.grid.2 l).trans (a.gain_mono x q l)
    change 0 ≤ δ*(⌊(a.advance x q).gain l/δ⌋:ℝ)
    apply mul_nonneg hδ.le
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg h' hδ.le)
  have lo (l : Fin 3) : x.gain l ≤ y.gain l + 1/(count d k j:ℝ) :=
    (a.gain_mono x q l).trans ((Move.floorPos_bounds hδ _ l).2.le.trans
      (add_le_add le_rfl he))
  refine ⟨⟨fine.finer,pos⟩,fun _ => fine,?_,?_⟩
  · intro l
    have u := (follow k x a q).2 l
    have b := a.advance_le x q
    have d' := (pi_norm_le_iff_of_nonneg (by linarith [a.time_nonneg] : 0 ≤ 2*a.time)).mp b l
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at d'
    change |y.gain l-O.c l| ≤ _
    rw [abs_le,spent_step]
    have v := abs_le.mp (h.near l)
    constructor <;> linarith [lo l,show y.gain l ≤ (a.advance x q).gain l from u,a.time_nonneg]
  intro dj l
  change _ ≤ y.gain l+_
  rw [spent_step]
  linarith [lo l,h.wire dj l]

end BorderRank.Steering.Frame
