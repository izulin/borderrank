import BorderRank.ExceptionalAngle

/-! # Integrated comparison of the horizontal and vertical costs -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Gauss.Mix
open Real MeasureTheory Filter Finset
variable {s t : ℝ} {I : Type} {p : Pt} (u : Mix I)

def shifted (s t : ℝ) (p : Pt) (b : Bool) (i : I) (x : Pt) :=
  (u.B*G (s+(t+u.τ i)) p (u.m i)) *
    G2 b (Gauss.time s (t+u.τ i)) (join s (t+u.τ i) p (u.m i)) x

theorem jet_mix (hs : 0 < s) (ht : 0 ≤ t) (p : Pt) (b : Bool) (x : Pt) :
    jet b s p (u.raw t) (u.slope t b) (u.curve t b) x =
    u.e*G2 b s p x + ∑ i ∈ u.S, u.shifted s t p b i x := by
  unfold jet raw slope curve
  rw [mul_add,mul_sum,mul_sum,mul_sum,mul_comm _ u.e,add_assoc,add_assoc,
    ← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have a := congrFun (jet_rule b hs (u.posT ht hi) p (u.m i)) x
  unfold jet at a
  unfold shifted
  linear_combination u.B*a

theorem integrated (hs : 0 < s) (ht : 0 ≤ t) (p : Pt) (b : Bool) :
    (∫ x, jet b s p (u.raw t) (u.slope t b) (u.curve t b) x * log (u.raw t x)) =
    u.e*(∫ x, G2 b s p x * log (u.raw t x)) +
      ∑ i ∈ u.S, (u.B*G (s+(t+u.τ i)) p (u.m i)) *
        ∫ x, G2 b (Gauss.time s (t+u.τ i)) (join s (t+u.τ i) p (u.m i)) x * log (u.raw t x) := by
  let W i x := u.shifted s t p b i x*log (u.raw t x)
  have ln := (u.nice ht).log u.pos (u.floor ht)
  have hh : Integrable (fun x => u.e*G2 b s p x*log (u.raw t x)) :=
    ln.byInt ((G2_int b hs p).const_mul _)
  have ii (i : I) (hi : i ∈ u.S) : Integrable (W i) :=
    ln.byInt ((G2_int b (time_pos hs (u.posT ht hi)) _).const_mul _)
  simp only [u.jet_mix hs ht p b,add_mul,sum_mul]
  rw [integral_add hh (integrable_finsetSum _ ii),integral_finsetSum _ ii]
  simp only [W,shifted,mul_assoc,integral_const_mul]

theorem bill (hs : 0 < s) (ht : 0 ≤ t) (hp : p.2 = 0) :
    (∫ x, jet false s p (u.raw t) (u.slope t false) (u.curve t false) x * log (u.raw t x)) ≤
    (∫ x, jet true s p (u.raw t) (u.slope t true) (u.curve t true) x * log (u.raw t x)) := by
  rw [u.integrated hs ht p false,u.integrated hs ht p true]
  apply add_le_add (mul_le_mul_of_nonneg_left (angular u ht hs hp) u.pos.le)
  apply sum_le_sum
  intro i hi
  have hm : (join s (t+u.τ i) p (u.m i)).2 = 0 := by simp [join,mix,u.axis _ hi,hp]
  exact mul_le_mul_of_nonneg_left (angular u ht (time_pos hs (u.posT ht hi)) hm)
    (mul_pos u.large (G_pos (add_pos hs (u.posT ht hi)) ..)).le

theorem discount (hs : 0 < s) (ht : 0 ≤ t) (hp : p.2 = 0) :
    H s p (u.fish t true) - H s p (u.fish t false) ≤
      u.curve (s+t) true p - u.curve (s+t) false p := by
  have e (b : Bool) := ibp hs p (u.nice ht) (u.nice1 ht b) (u.nice2 ht b)
    u.pos (u.floor ht) (u.d1 ht b) (u.d2 ht b)
  unfold fish
  rw [e true,e false,u.smooth2 hs ht,u.smooth2 hs ht]
  linarith only [u.bill hs ht hp]

end BorderRank.Exceptional.Gauss.Mix
