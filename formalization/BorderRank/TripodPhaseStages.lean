import BorderRank.TripodEstimates

/-! Constant mesh phases. A change in the prescribed mean on the first
halving balances the length decreases. The same change will cancel
the dependence of the expected price on the entering output. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath Targets
set_option maxHeartbeats 1200000

variable {as bs : List Move} {d : Triple} {h t ε δ : ℝ}

theorem expect_bound {α : Type*} (μ : Law α) (f : α → ℝ) {u : ℝ}
    (bound : ∀ x, |f x| ≤ u) : |μ.expect f| ≤ u := by
  apply le_trans (μ.abs_expect f)
  exact (μ.mono (g := fun _ => u) bound).trans (μ.expect_const _).le

theorem average_error {α : Type*} (μ : Law α) (f g : α → ℝ) {u : ℝ}
    (bound : ∀ x, |f x - g x| ≤ u) : |μ.expect f - μ.expect g| ≤ u := by
  rw [← Law.expect_sub]
  exact expect_bound _ _ bound

def outDev (v : Triple) (i : Fin 3) (x : Position) := Move.unit x.out i - v i

/-- Track the discrepancy of target counts in the mean output. The expected
one-step coefficient is the telescoping ratio of adjacent lengths. -/
theorem output_moves {m : ℕ} {l : Plan} {v Y : Triple}
    (hd : ∀ k ≤ l.length, ‖Y + delta v (l.take k)‖ ≤ 14) (i : Fin 3) (x : Position) :
    |(Move.run (moves m l) x).expect (outDev v i) -
      exp (-Move.duration (moves m l)) * (outDev v i x - meshSize (m+l.length)*Y i)| ≤
      14*meshSize m + 28*l.length*meshSize m^2 := by
  induction l generalizing Y x with
  | nil =>
    have he : delta v [] = 0 := by ext; simp [delta]
    have hY : ‖Y‖ ≤ 14 := by simpa [he] using hd 0 le_rfl
    simp only [moves,Move.run,Law.expect,Move.duration,neg_zero,exp_zero,List.length_nil,
      Nat.add_zero,one_mul,sub_sub_cancel,abs_mul,abs_of_pos (mesh_pos m),Nat.cast_zero]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left ((coord_le Y i).trans hY) (mesh_pos m).le
  | cons j l ih =>
    let a := act (m+l.length) j
    let Y' := Y + (Move.unit j-v)
    have hs : meshSize (m+(j::l).length) = a.θ := by
      simp only [a,act,meshSize,List.length_cons,Nat.cast_add,Nat.cast_succ]
      ring
    have hd' (k : ℕ) (hk : k ≤ l.length) : ‖Y' + delta v (l.take k)‖ ≤ 14 := by
      have hh := hd (k+1) (by simpa using hk)
      rw [List.take_succ_cons,delta_cons,← add_assoc] at hh
      exact hh
    have he : delta v [] = 0 := by ext; simp [delta]
    have hy : |Y i| ≤ 14 := (coord_le _ _).trans (by simpa [he] using hd 0 (Nat.zero_le _))
    have hy' : |Y' i| ≤ 14 := (coord_le _ _).trans (by simpa [he] using hd' 0 (Nat.zero_le _))
    let φ := meshSize (m+l.length)
    let τ := exp (-Move.duration (moves m l))
    have hτ : τ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Move.duration_nonneg _))
    have hφ : φ ≤ meshSize m := mesh_anti (by omega)
    have hθ : a.θ ≤ meshSize m := a.time_ge.trans ((time_le _ _).trans hφ)
    have h₁ : |(a.θ-φ)*Y' i| ≤ meshSize m^2 * 14 := by
      rw [abs_mul]
      exact mul_le_mul ((mesh_diff _ _).trans (pow_le_pow_left₀ (mesh_pos _).le hφ 2))
        hy' (abs_nonneg _) (sq_nonneg _)
    have h₂ : |a.θ^2*Y i| ≤ meshSize m^2 * 14 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ a.lo hθ 2) hy (abs_nonneg _) (sq_nonneg _)
    have h₃ : |τ*((a.θ-φ)*Y' i-a.θ^2*Y i)| ≤ 28*meshSize m^2 := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      apply (mul_le_of_le_one_left (abs_nonneg _) hτ).trans
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
    let f := fun y => τ * (outDev v i y - φ * Y' i)
    have h₄ := average_error (a.step x)
      (fun y => (Move.run (moves m l) y).expect (outDev v i)) f (ih hd')
    have ht :
        (a.step x).expect f - exp (-(a.time+Move.duration (moves m l))) *
        (outDev v i x-a.θ*Y i) = τ*((a.θ-φ)*Y' i-a.θ^2*Y i) := by
      rw [neg_add,exp_add,Move.no_reset]
      change (1-a.θ)*f (a.advance x false) + a.θ*f (a.advance x true) - _ = _
      simp only [f,τ,outDev,Move.advance,ite_true,Bool.false_eq_true,ite_false,Y',
        Pi.add_apply,Pi.sub_apply]
      change (1-a.θ)*_ + a.θ*(exp _ * (Move.unit j i - v i - _)) - _ = _
      ring
    rw [hs,moves,Move.run,Law.expect_bind,Move.duration,List.length_cons,Nat.cast_succ]
    rw [← ht] at h₃
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₄,abs_le.mp h₃]

structure Block (as : List Move) (d : Triple) (h ε : ℝ) : Prop where
  time : Move.duration as = h
  mesh : Move.meshCost as ≤ ε
  reliable : Move.Reliable (thirds+d) as (2*ε)
  output (i : Fin 3) (x : Position) :
    |(Move.run as x).expect (outDev (thirds+d) i) -
      exp (-h)*outDev (thirds+d) i x| ≤ 42*ε

theorem Block.nonneg (ha : Block as d h ε) : 0 ≤ ε :=
  (Move.mesh_nonneg _).trans ha.mesh

theorem Block.time_nonneg (ha : Block as d h ε) : 0 ≤ h :=
  (Move.duration_nonneg _).trans ha.time.le

theorem Block.append (ha : Block as d h ε) (hb : Block bs d t δ) :
    Block (as++bs) d (h+t) (ε+δ) := by
  have hm (l r : List Move) : Move.meshCost (l++r) = Move.meshCost l + Move.meshCost r := by
    induction l <;> simp [Move.meshCost, *,add_assoc]
  constructor
  · rw [Move.duration_append,ha.time,hb.time]
  · rw [hm]
    exact add_le_add ha.mesh hb.mesh
  · rw [mul_add]
    exact ha.reliable.append hb.reliable
  · intro i x
    have he := average_error (Move.run as x)
      (fun y => (Move.run bs y).expect (outDev (thirds+d) i))
      (fun y => exp (-t)*outDev (thirds+d) i y) (hb.output i)
    rw [Law.expect_mul] at he
    have hf := mul_le_mul_of_nonneg_left (ha.output i x) (exp_pos (-t)).le
    have hg := mul_le_of_le_one_left (show 0 ≤ 42*ε by have := ha.nonneg; positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hb.time_nonneg))
    rw [← abs_of_pos (exp_pos (-t))] at hf
    rw [← abs_mul] at hf
    rw [Move.run_append,neg_add,exp_add,abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp (hf.trans (by simpa using hg : |exp (-t)| *(42*ε) ≤ 42*ε))]

theorem block_one {l : Plan} {r : ℕ} (hr : 1 ≤ r) (hl : l.length = r)
    (hv : ‖thirds+d‖ ≤ 1) (hd : Discrepancy l (thirds+d) 14) :
    Block (halving l) d (log 2) (1/r) := by
  subst r
  refine ⟨duration_halving hr,mesh_halving hr,?_,?_⟩
  · simpa [div_eq_mul_inv] using reliable_halving hv hv hr hd
  · intro i x
    have he := output_moves (m := l.length-1) (Y := 0)
      (fun k hk => by rw [zero_add]; exact delta_bound hd k hk) i x
    have hp : (0:ℝ) < l.length := by exact_mod_cast hr
    have hβ : meshSize (l.length-1) = 1/(l.length:ℝ) := by
      rw [meshSize,Nat.cast_sub hr,Nat.cast_one,sub_add_cancel]
    rw [← halving,duration_halving hr,hβ,Pi.zero_apply,mul_zero,sub_zero] at he
    exact he.trans (by field_simp; linarith)

end BorderRank.Tripod.Capped
