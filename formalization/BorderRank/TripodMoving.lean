import BorderRank.TripodRows

/-! Threshold register comparison, including the passage from ordinary
formulas to the border limit. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace BorderRank.Tripod.Moving
open Finset Real
open scoped Classical
universe u
variable {K : Type u} [Field K] {h : Arms} {s : Contact K h} {T : Tensor K}
  {R : ℕ} {v : ℝ}

theorem boundary (s : Contact K h) (P : Tensor K) (L : Type) [Fintype L]
    (r : unitTensor K R ⊵ T) {c : ℝ}
    (f : ∀ t : Formula K R T.shape, s.f (P.prod (many ((unitTensor K R).image t) L)) ≤ c) :
    s.f (P.prod (many T L)) ≤ c := by
  apply s.closed _ c
  intro q hq vanish
  let g : Coeff K T.shape → Coeff K (P.prod (many T L)).shape :=
    fun a i j k => P.val i.1 j.1 k.1 * ∏ l : L,a (i.2 l) (j.2 l) (k.2 l)
  have test : ∀ i j k, Test K T.shape (fun t => g t i j k) :=
    fun i j k => (Test.const _).mul (Test.prod fun _ => Test.coord ..)
  exact r _ (hq.subst test) (fun t => vanish _ (f t))

namespace Plan
variable (u : Plan s T R v)

theorem row_price (ctl : Control s) (pr : 0 < R) (F : Family u.B u.Q u.J u.D)
    (t : Formula K R T.shape) (p : Formula K (R^u.B) u.P.shape) (i : Fin u.J) :
    s.f ⟨_,remove (blocks F t p) i⟩ ≤ (R:ℝ)^(u.B*u.Q) / u.J := by
  rw [remove_eq]
  have e := ctl (I:=(register (blocks F t p)).shape)
    u.P.shape.X (Fin (u.B-u.D) → T.shape.Y) (Fin (u.B-u.D) → T.shape.Z)
    joint plain plain u.a u.a u.a false true true
    (F.left i t.x (fun v m => p.x v (number u.B R m)))
    (F.right i t.y (fun v m => p.y v (number u.B R m)))
    (F.right i t.z (fun v m => p.z v (number u.B R m)))
    u.pj pr u.pa u.ale u.pa u.ale u.pa u.ale (F.left_local i ..)
    (F.right_local i ..) (F.right_local i ..)
  refine e.trans ?_
  have jp : 0 < (u.J:ℝ) := by exact_mod_cast u.pj
  rw [total_distance h u.pa u.pq u.dm]
  apply (log_le_log_iff (exp_pos _) (by positivity)).mp
  rw [log_exp,log_div (by positivity) jp.ne',log_pow]
  simp only [send,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,
    Nat.cast_sub u.dm,Nat.cast_mul,Bool.false_eq_true,ite_false,ite_true]
  linarith only [u.high]

theorem input (ctl : Control s) (pr : 0 < R) (r : unitTensor K R ⊵ T) :
    (u.J:ℝ) * s.f (u.P.prod (many T (Old u.B u.Q))) ≤
      2 * ((R:ℝ)^(u.B*u.Q) * (u.J:ℝ)^(h.Y+h.Z)) := by
  have jp : 0 < (u.J:ℝ) := by exact_mod_cast u.pj
  have j1 : 1 ≤ (u.J:ℝ) := by exact_mod_cast u.pj
  obtain ⟨F⟩ := family u.pq u.dm u.agreement
  obtain ⟨p,hp⟩ := u.exactP
  have ep : (unitTensor K (R^u.B)).image p = u.P := congrArg (Tensor.mk _) hp
  apply (le_div_iff₀' jp).mp
  apply boundary s u.P _ r
  intro t
  apply (le_div_iff₀' jp).mpr
  have b := register_rows s _ _ (blocks_diag F t p) u.pj
  rw [ep] at b
  refine b.trans ((add_le_add (blocks_cost F t p s) (sum_le_sum
    (fun a _ => u.row_price ctl pr F t p a))).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ jp.ne']
  have e := mul_le_mul_of_nonneg_left (one_le_rpow j1 (add_nonneg h.Ypos.le h.Zpos.le))
    (show 0 ≤ (R:ℝ)^(u.B*u.Q) by positivity)
  linarith only [e]

end Plan

theorem conclude (s : Contact K h) (ctl : Control s) (pt : 0 < s.f T)
    (r : unitTensor K R ⊵ T) (u : Plan s T R v) : v ≤ log R := by
  have rp : 0 < (R:ℝ) := by rw [← s.diag]; exact pt.trans_le (s.mono r)
  have jp : 0 < (u.J:ℝ) := by exact_mod_cast u.pj
  have pb : 0 < (u.B:ℝ) := by exact_mod_cast u.pb
  have pq : 0 < (u.Q:ℝ) := by exact_mod_cast u.pq
  have p := u.pp
  have a := u.input ctl (Nat.cast_pos.mp rp) r
  rw [s.mul,many_price] at a
  have b := log_le_log (by positivity) a
  rw [log_mul jp.ne' (by positivity),log_mul p.ne' (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow jp,log_pow] at b
  have dm : u.B ≤ u.B*u.Q := Nat.le_mul_of_pos_right _ u.pq
  simp only [Old,Fintype.card_fin,Nat.cast_sub dm,Nat.cast_mul] at b
  apply le_of_mul_le_mul_left _ (mul_pos pb pq)
  linarith only [u.low,b]

end BorderRank.Tripod.Moving
