import BorderRank.LogGrid
import BorderRank.Deadlines

/-! One stationary target for each point of the grid in Appendix C.
The unknown absolute constants in the local steering estimate are
absorbed into a single factor after rounding. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Density Steering
set_option autoImplicit false
set_option maxHeartbeats 1100000

def goal (L B x : ℝ) : Triple :=
  fun i => 8/9*L+B+(if i=0 then -2*x else x)

def separation (B : ℝ) := 32*(1+labelFactor+B)

theorem sep_ge {B : ℝ} (hb : 1 ≤ B) : 1 ≤ separation B := by
  unfold separation
  linarith [labelFactor_pos]

theorem coordinate_cost {L B x d : ℝ} (hl : 4*x ≤ L) (hx : 0 ≤ x) (hb : 0 ≤ B) (hd : 1 ≤ d) :
    2*exp ((1+labelFactor)*d) * Walk.cost symmetric (Walk.roundCap (goal L (B*d) x)) ≤
      exp ((separation B/4)*d) * exp L := by
  have a := Walk.roundCap_cost symmetric (c := goal L (B*d) x) (by
    intro i
    unfold goal
    split <;> nlinarith)
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * exp ((1+labelFactor)*d))).trans
  rw [← exp_log (by norm_num : (0:ℝ)<2),← exp_add,← exp_add,← exp_add,exp_le_exp]
  have e : Walk.price symmetric (goal L (B*d) x) = L+9/8*B*d := by
    norm_num [Walk.price,goal,symmetric];ring
  rw [e,exp_log (by norm_num : (0:ℝ)<2)]
  unfold separation
  linarith only [Clock.logtwo.2,hd,mul_nonneg labelFactor_pos.le (by linarith : 0 ≤ d),
    mul_nonneg hb (by linarith : 0 ≤ d)]

theorem coordinate_growth {L B x d : ℝ} (hl : 0 ≤ L) (hx : 0 ≤ x) (hb : 1 ≤ B)
    (hd : 1 ≤ d) (i : Fin 3) (hi : i ≠ 0) :
    16*exp (separation B/4*d) * (Walk.roundCap (goal L (B*d) x) i:ℝ)^((3:ℝ)/8) ≤
      (Walk.roundCap (goal L (B*d) (x+separation B*d)) i:ℝ)^((3:ℝ)/8) := by
  let f := fun z => (Walk.roundCap (goal L (B*d) z) i:ℝ)
  have pos (z) : 0 < f z := (Walk.roundCap_pos _).real i
  have e : exp (goal L (B*d) x i) ≤ f x := Nat.le_ceil _
  have t : log (f x) ≤ goal L (B*d) x i + 1 := by
    rw [← exp_le_exp,exp_log (pos _),exp_add]
    have a : f x < exp (goal L (B*d) x i)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    have u : 1 ≤ exp (goal L (B*d) x i) := one_le_exp_iff.mpr (by
      simp only [goal,hi,ite_false];positivity)
    linarith only [a,u,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (goal L (B*d) x i)).le]
  let y := x+separation B*d
  have l : goal L (B*d) y i ≤ log (f y) := by
    rw [← exp_le_exp,exp_log (pos _)]
    exact Nat.le_ceil _
  change 16 * _ * (f x)^_ ≤ f y ^ _
  rw [rpow_def_of_pos (pos _),rpow_def_of_pos (pos _),← exp_log (by norm_num : (0:ℝ)<16),
    ← exp_add,← exp_add,exp_le_exp]
  have h : log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num
    linarith [Clock.logtwo.2]
  have a : 64 ≤ separation B := by unfold separation;linarith [labelFactor_pos]
  simp only [goal,hi,ite_false,y] at l t
  linarith only [t,l,h,mul_le_mul a hd (by norm_num) (by linarith : 0 ≤ separation B)]

def Targeting (B : ℝ) : Prop :=
  ∀ (d : ℝ) (J M a : ℕ) (H : ℕ → ℝ) (m : ℕ → ℕ),
    1 ≤ d → 1 ≤ J → 1 ≤ M → 1 ≤ a →
    (∀ i ∈ Ico J (J+M), 1 ≤ H i) →
    (∀ i ∈ Ico J (J+M), (m i : ℝ) ≤ 2*a*exp (rate*i)*H i) →
    B * ray 1 d M < ∑ i ∈ Ico J (J+M), 1 / H i^2 →
    ∃ (S : ℕ) (A : Walk.Size) (o : Walk.Leg) (L : ℝ),
      0 < S ∧ A 0 + A 1 + A 2 ≤ S ∧ 4*√(M:ℝ) ≤ L ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ √(M:ℝ) → Play J M m (goal L (B*d) x) A ⟨o,0⟩ (exp L)) ∧
      (∑ i ∈ Ico J (J+M), 1/H i^2)*S^2 ≤
        B * (a * exp L)^2 * M * logarithm (d^2) M

theorem net {B : ℝ} (hb : 1 ≤ B) (t : Targeting B) :
    LargeList (B * separation B ^ 2) := by
  intro d J M a H m hd hj hm ha hH hs large
  have hd' : 0 < d := by linarith
  have hsep := sep_ge hb
  have ps : 0 < separation B := by linarith
  have r : 0 ≤ ray 1 d M := by
    unfold ray
    exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨S,A,o,L,p,len,pl,play,b⟩ :=
    t d J M a H m hd hj hm ha hH hs
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hsep)) r) large)
  let n := ⌊√(M:ℝ)/(separation B*d)⌋₊+1
  let x (j : Fin n) := j.val * (separation B*d)
  have lo (j) : 0 ≤ x j := by unfold x;positivity
  have hi (j : Fin n) : x j ≤ √(M:ℝ) :=
    (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans
      (Nat.floor_le (by positivity)))
  have spaced (i : Fin 3) (ne : i ≠ 0) :
      Sharing.Spaced (exp (separation B/4*d))
        (fun j => (Walk.roundCap (goal L (B*d) (x j)) i:ℝ)^((3:ℝ)/8)) := by
    intro j k e
    have eq : x j = x k + separation B*d := by unfold x; rw [e,Nat.cast_succ];ring
    dsimp only
    rw [eq]
    exact coordinate_growth (by linarith [sqrt_nonneg (M:ℝ)]) (lo k) hb hd i ne
  refine ⟨⟨n,S,A,o,fun i => goal L (B*d) (x i),exp L,exp (separation B/4*d),
    Nat.succ_pos _,p,exp_pos _,len,fun i => play _ (lo i) (hi i),
    fun i => coordinate_cost (by linarith [hi i]) (lo i) (by linarith) hd,
    spaced 1 (by decide),spaced 2 (by decide),b.trans ?_⟩⟩
  have v : √(M:ℝ) ≤ n * (separation B*d) := by
    rw [← div_le_iff₀ (by positivity)]
    unfold n;push_cast;exact (Nat.lt_floor_add_one _).le
  have u := pow_le_pow_left₀ (sqrt_nonneg _) v 2
  rw [sq_sqrt (by positivity)] at u
  have hl : 0 ≤ logarithm (d^2) M := log_nonneg (le_add_of_nonneg_right (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (show 0 ≤ B*(a*exp L)^2 by positivity)) hl) ?_
  unfold logarithm ray
  exact le_of_eq (by ring)

end BorderRank.Tripod.Capped
