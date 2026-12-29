import BorderRank.ExceptionalClip

/-! # The continuation inequality on actual integral plays -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Stop
variable {k a n : ℕ} {c U R t s u b d : ℝ} {H : Arms} {w : ℝ × ℝ} {q x : Triple}
    {y : Position} {I : Type} {S : Finset I} {v : I → ℝ × ℝ} {l : I → ℕ} {as : List Move}

theorem segment (r : Room k R c U) (h : Patch H c)
    (v : Histogram h.dir (slots k)) (j : ℕ) :
    ∃ as, Ready (v.lens (j+halvings k)) (v.lens j) as ∧
      Segment (poly k) (span k) (eps k) (z H) as := by
  obtain ⟨sch⟩ := v.phase r.slots_le (halvings_min k) j (d:=0)
    (by simp [total]) (by simpa using h.dir.pos.le)
  have b := sch.one
  rw [smul_zero] at b
  have g := (b.append sch.more).base
  rw [← sch.elapsed,← sch.error,add_zero] at g
  have me := g.reliable
  rw [add_sub_cancel] at me
  exact ⟨_,sch.ready,⟨r.regular h,g.time,g.mesh,me,span_one k,r.toLarge.eps_small,
    r.toLarge.precise⟩⟩

def near (k : ℕ) (H : Arms) (q x : Triple) (u : ℝ) (y : Position) :=
  0 < moment k H q x u y ∧ need k H q x-u ≤ poly k^6400 + span k

theorem forward (r : Large k) (h : Patch H c)
    (g : Segment (poly k) (span k) (eps k) (z H) as)
    (b : need k H q x-u ≤ M k) (e : ¬near k H q x u y) :
    moment k H q x u y ≤ (Move.run as y).expect (moment k H q x (u+span k)) := by
  rcases (clip_pos k (need k H q x-u) (radial (z H) (lag H q x y))).eq_or_lt with hl|hl
  · exact le_trans hl.ge ((Move.run as y).nonneg (fun _ => clip_pos ..))
  obtain ⟨ht,hd,eq⟩ := clip_active hl
  have ex : poly k^6400 + span k < need k H q x-u := lt_of_not_ge (fun he => e ⟨hl,he⟩)
  have lo : poly k^6400 ≤ need k H q x-(u+span k) := by linarith only [ex]
  have pipe : Tube (poly k) (need k H q x-u) (radial (z H) (lag H q x y)) (span k) :=
    ⟨r.big,(pmono k (by decide)).trans ht,hd,g.toRegular.nonneg _,span_low k,r.span_high⟩
  have eb : eps k*(need k H q x-u) ≤ 1 := by
    simpa using (mul_le_mul_of_nonneg_left b (eps_pos k).le).trans
      (show eps k*M k ≤ 1 by simpa using r.eps_le (by decide : 1 ≤ 49))
  have ht := g.heat_step pipe eb (total_lag h q x y) y
  unfold moment
  rw [eq]
  apply le_trans (sub_le_sub ht le_rfl)
  rw [← Steering.Law.expect_const (Move.run as y) (exp (-(poly k^2))),← Steering.Law.expect_sub]
  apply Steering.Law.mono
  intro v
  rw [lag_step H q x y v,clip,ite_eq_left lo,sub_add_eq_sub_sub]
  exact le_max_right ..

def value (k : ℕ) (H : Arms) (q : Triple) (S : Finset I) (v : I → ℝ × ℝ)
    (l : I → ℕ) (n : ℕ) (u : ℝ) (y : Position) :=
  sum k H q S v l u y / poly k^8 - |Stop.excess H u y| - (n:ℝ)*(3072*poly k*eps k)

theorem drift (g : Segment (poly k) (span k) (eps k) (z H) as)
    (y : Position) (u : ℝ) :
    (Move.run as y).expect (fun y' => |Stop.excess H (u+span k) y'|) ≤
      |Stop.excess H u y| + 3072*poly k*eps k := by
  apply le_trans _ (add_le_add le_rfl (g.cash_le y))
  rw [← Steering.Law.expect_const (Move.run as y) |Stop.excess H u y|,← Steering.Law.expect_add]
  apply Steering.Law.mono
  intro y'
  have e : Stop.excess H (u+span k) y' = Stop.excess H u y + cash (z H) (span k) y y' := by
    rw [Stop.excess,Stop.excess,cash,← rate_eq,rate_sub]
    ring
  rw [e]
  exact abs_add_le ..

theorem advance (f : Cloud k a R c U H w t S v l) (hu : 0 ≤ u)
    (g : Segment (poly k) (span k) (eps k) (z H) as)
    (e : ∀ i ∈ S, ¬near k H (target (start k a w) t) (logs (v i) (l i)) u y) :
    value k H (target (start k a w) t) S v l (n+1) u y ≤
      (Move.run as y).expect (value k H (target (start k a w) t) S v l n (u+span k)) := by
  let q := target (start k a w) t
  have he : sum k H q S v l u y ≤
      (Move.run as y).expect (sum k H q S v l (u+span k)) := by
    unfold sum
    rw [Steering.Law.expect_sum]
    apply sum_le_sum
    intro i hi
    have b := (f.toWindow.needs (f.ok i hi).2.2 (f.ok i hi).2.1).2
    exact forward f.room.toLarge f.patch g ((sub_le_self _ hu).trans
      (b.trans (all_time f.room.toLarge))) (e i hi)
  unfold value
  rw [Steering.Law.expect_sub,Steering.Law.expect_sub,Steering.Law.expect_div,Steering.Law.expect_const,Nat.cast_succ]
  unfold q at he
  linarith only [drift g y u,div_le_div_of_nonneg_right he (pow_pos (poly_pos k) 8).le]

theorem safe_aux {v z a p : ℝ} (u : v ≤ 1) (ha : 0 ≤ a) (hp : 8 ≤ p) (hv : 0 < v - |z| - a) :
    |z| ≤ p/8 ∧ v - |z| - a ≤ exp z := by
  constructor
  · linarith only [u,hv,ha,hp]
  linarith only [u,ha,add_one_le_exp z,neg_le_abs z]

theorem safe (f : Cloud k a R c U H w t S v l) (hu : 0 ≤ u)
    (hv : 0 < value k H (target (start k a w) t) S v l n u y) :
    |Stop.excess H u y| ≤ poly k^2/8 ∧
    value k H (target (start k a w) t) S v l n u y ≤ exp (Stop.excess H u y) := by
  have hp := poly_pos k
  have he := eps_pos k
  have upper : sum k H (target (start k a w) t) S v l u y/poly k^8 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (cap f hu y).trans (pmono _ (by decide))
  have pos : 0 ≤ (n:ℝ)*(3072*poly k*eps k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hp.le) he.le)
  exact safe_aux upper pos ((by linarith only [f.room.big] : (8:ℝ) ≤ poly k).trans
    (pmono1 _ (by decide))) hv

end BorderRank.Exceptional.Planar
