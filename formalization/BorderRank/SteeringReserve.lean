import BorderRank.SteeringLedger

/-! A telescoping reserve for all split and scale changes. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Frame
open Real
set_option maxHeartbeats 900000

def D (d k j : ℕ) := min (d+j) (Clock.R k)

def cap (d j u : ℕ) : ℝ :=
  10000 * (1 - 1/((d:ℝ)+j) + 1/((u:ℝ)+1))

variable {d k j u n r : ℕ} {A : Frame d k}

theorem cap_max (d j u : ℕ) : cap d j u ≤ ceiling := by
  have h : (1:ℝ)/((u:ℝ)+1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr; simp
  unfold cap ceiling
  linarith [show (0:ℝ) ≤ 1/((d:ℝ)+j) by positivity]

theorem cap_start (hd : 1 ≤ d) (u : ℕ) : 0 ≤ cap d 0 u := by
  have h : (1:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
  unfold cap
  rw [Nat.cast_zero,add_zero]
  linarith [show (0:ℝ) ≤ 1/((u:ℝ)+1) by positivity]

theorem D_min (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) : 10 ≤ D d k j := by
  unfold D;omega

theorem D_hi : D d k j ≤ Clock.R k := min_le_right _ _
theorem D_lo : D d k j ≤ d+j := min_le_left _ _

theorem D_next : D d k j ≤ D d k (j+1) := by unfold D;omega

theorem diff {x : ℝ} (h : 1 ≤ x) : 1/(2*x^2) ≤ 1/x - 1/(x+1) := by
  have hx : 0 < x := by linarith
  field_simp
  linarith

theorem cap_step (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k)
    (hu : u+1 ≤ 4*Clock.R k) :
    cap d j (u+1) + Clock.mesh (D d k j)*debit (D d k j) + reduction (Clock.R k)
      ≤ cap d (j+1) u := by
  have lo := D_min (j:=j) hd hr
  have hp : (1:ℝ) ≤ D d k j := by exact_mod_cast (show 1 ≤ D d k j by omega)
  have hr' : (1:ℝ) ≤ Clock.R k := by exact_mod_cast (show 1 ≤ Clock.R k by omega)
  have dmax : (D d k j:ℝ) ≤ Clock.R k := by exact_mod_cast D_hi
  have m : (Clock.mesh (D d k j):ℝ) ≤ 2*(D d k j:ℝ)^6 := by exact_mod_cast Clock.mesh_le lo
  have h : Clock.mesh (D d k j)*debit (D d k j) ≤ 200/(D d k j:ℝ)^2 := by
    unfold debit
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (D d k j:ℝ)),
      pow_le_pow_right₀ hp (by decide : 8 ≤ 24)]
  have t : reduction (Clock.R k) ≤ 100/(D d k j:ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) dmax _)
  have hj : (1:ℝ) ≤ (d:ℝ)+j := by exact_mod_cast (show 1 ≤ d+j by omega)
  have x := diff hj
  have y := diff (show (1:ℝ) ≤ (u:ℝ)+1 by simp)
  have z : 300/(D d k j:ℝ)^2 ≤ 10000*(1/(2*((d:ℝ)+j)^2) + 1/(2*((u:ℝ)+1)^2)) := by
    rcases le_total (d+j) (Clock.R k) with a|a
    · rw [D,min_eq_left a,Nat.cast_add]
      field_simp
      nlinarith [sq_nonneg ((d:ℝ)+j),sq_nonneg ((u:ℝ)+1)]
    · rw [D,min_eq_right a]
      have b : (u:ℝ)+1 ≤ 4*(Clock.R k:ℝ) := by exact_mod_cast hu
      have e : 300/(Clock.R k:ℝ)^2 ≤ 10000*(1/(2*((u:ℝ)+1)^2)) := by
        field_simp
        linarith [pow_le_pow_left₀ (by positivity) b 2,sq_nonneg (Clock.R k:ℝ)]
      linarith [show (0:ℝ) ≤ 1/(2*((d:ℝ)+j)^2) by positivity]
  unfold cap
  rw [Nat.cast_succ,Nat.cast_succ,← add_assoc (d:ℝ) (j:ℝ) 1]
  rw [show 300/(D d k j:ℝ)^2 = 200/(D d k j:ℝ)^2 + 100/(D d k j:ℝ)^2 by ring] at z
  linarith

structure Valid (A : Frame d k) (j u : ℕ) : Prop where
  sizes : Clock.Sizes (Clock.R k) A.a A.i A.H A.K
  moves : A.i + (u-Clock.R k)*(2*Clock.R k^6) ≤ 6*Clock.R k^7
  lo : 1 ≤ A.a
  hi : A.a ≤ 4*D d k j^30
  charge : A.σ ≤ cap d j u

structure Middle (A : Frame d k) (j u n : ℕ) : Prop where
  sizes : Clock.Sizes (Clock.R k) A.a A.i A.H A.K
  moves : A.i + n + (u-Clock.R k)*(2*Clock.R k^6) ≤ 6*Clock.R k^7
  lo : 2*D d k j^30 ≤ A.a
  hi : A.a ≤ 4*D d k j^30
  charge : A.σ + n*debit (D d k j) + reduction (Clock.R k) ≤ cap d (j+1) u

def enter (d k : ℕ) : Frame d k :=
  ⟨1,0,Clock.R k^200,Clock.R k^200,0⟩

theorem enter_valid (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) (hu : u ≤ 4*Clock.R k) :
    (enter d k).Valid 0 u := by
  refine ⟨by simpa [enter] using Clock.Sizes.initial (Clock.R k) 1,?_,le_rfl,?_,
    cap_start (by omega) _⟩
  · change 0+(u-Clock.R k)*(2*Clock.R k^6) ≤ _
    rw [zero_add]
    exact (Nat.mul_le_mul_right _ (by omega : u-Clock.R k ≤ 3*Clock.R k)).trans
      (le_of_eq (by ring))
  have := D_min (j:=0) hd hr
  change 0 < 4*D d k 0^30
  positivity

def advance (A : Frame d k) (j : ℕ) : Frame d k :=
  ⟨A.a,A.i+1,A.H-4*D d k j^30,A.K+2*D d k j^30,A.σ+debit (D d k j)⟩

theorem Middle.next (h : A.Middle j u (n+1)) (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) :
    (A.advance j).Middle j u n := by
  have hp := D_min (j:=j) hd hr
  refine ⟨h.sizes.move ((by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 2*D d k j^30).trans h.lo) D_hi,?_,
    h.lo,h.hi,?_⟩
  · simp only [advance]; have := h.moves;omega
  have e := h.charge
  rw [Nat.cast_succ] at e
  simp only [advance]
  linarith

theorem Middle.close (h : A.Middle j u 0) (hd : 10 ≤ d) (hr : 32 ≤ Clock.R k) :
    A.Valid (j+1) u ∧ A.σ + reduction (Clock.R k) ≤ cap d (j+1) u := by
  have hp := D_min (j:=j) hd hr
  have hσ := h.charge
  rw [Nat.cast_zero,zero_mul,add_zero] at hσ
  refine ⟨⟨h.sizes,h.moves,(by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 2*D d k j^30).trans h.lo,
    h.hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left D_next _)),?_⟩,hσ⟩
  exact (le_add_of_nonneg_right (by unfold reduction; positivity)).trans hσ

theorem Middle.limit (h : A.Middle j u n) : A.σ ≤ ceiling := by
  apply le_trans _ (h.charge.trans (cap_max _ _ _))
  unfold reduction debit
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end BorderRank.Steering.Frame
