import BorderRank.TripodRectNoise

/-! The martingale covariance at a general direction, from the three traces. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath
open Shape (Direction)
set_option maxHeartbeats 1500000
variable {g : Direction} {as : List Move} {d : Triple} {h H ε : ℝ}

theorem Batch.wire_mean (ha : Batch g as d h ε) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) :
    ‖avg (Move.proxy as x) (fun u => u.pos.gain) - x.gain - h • side g.z‖ ≤
      1100*(1+H*‖d‖) := by
  have h₀ := ha.time_nonneg
  have hm := ha.avg_error x
  have hv : ‖g.z‖ ≤ 1 := g.small
  have hedge : ‖(2*h) • d + avg (Move.proxy as x) (Move.centered x)‖ ≤ 2*H*‖d‖+2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_of_nonneg (show 0 ≤ 2*h by positivity)]
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg d)])
      (avg_centered_le _ _)
  have h₁ : ‖Steering.gain g.z ((2*h) • d + avg (Move.proxy as x) (Move.centered x))‖ ≤
      4*(2*H*‖d‖+2) := by
    apply (gain_le _ _).trans
    exact mul_le_mul (by linarith) hedge (norm_nonneg _) (by norm_num)
  have eq :
      avg (Move.proxy as x) (fun u => u.pos.gain) - x.gain - h • side g.z =
      avg (Move.proxy as x) (err g h d x) +
      Steering.gain g.z ((2*h) • d + avg (Move.proxy as x) (Move.centered x)) +
      avg (Move.proxy as x) (quadratic h d x) := by
    unfold err
    simp only [leading_expand]
    change _ = avg _ (fun u => _ - (_ + quadratic h d x u)) + _ + _
    rw [avg_sub,avg_sub,avg_const,avg_add,avg_gain,avg_add,avg_add,avg_const,avg_const,
      add_assoc (h • g.z),gain_add,gain_smul,gain_self]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have h₂ := (mul_le_of_le_one_right h₀ hs).trans hh
  linarith only [ha.avg_quadratic x,hm,he,h₁,hs,mul_le_mul_of_nonneg_left h₂ (norm_nonneg d),
    mul_nonneg (show 0 ≤ H by linarith) (norm_nonneg d)]

theorem Batch.trace (ha : Batch g as d h ε) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) (i : Fin 3) :
    |(Move.proxy as x).expect (fun u => quad (Move.unit i) u.M) - 2*h*side g.z i| ≤
      7000*(1+H*‖d‖) := by
  have hp (j : Fin 3) : 0 ≤ Move.unit i j ∧ Move.unit i j ≤ 1 := by
    unfold Move.unit; split <;> norm_num
  have q : quad (Move.unit i) 0 = 0 := by simp [quad]
  have ht := Move.trace_walk hp as ⟨x,0⟩
  change Move.deficit _ _ ≤ (Move.proxy as x).expect _ ∧
    (Move.proxy as x).expect _ ≤ Move.deficit _ _ + _ at ht
  unfold Move.deficit at ht
  simp only [q,sub_zero,Law.expect_sub,Law.expect_mul,avg_dot] at ht
  have hv := (dot_le (Move.unit i) _).trans
    (mul_le_mul (by linarith [Move.unit_le i] : 3*‖Move.unit i‖ ≤ 3)
      (ha.wire_mean he hs hH hh x) (norm_nonneg _) (by norm_num))
  have h₁ : dot (Move.unit i) (side g.z) = side g.z i := by
    fin_cases i <;> norm_num [dot,Move.unit]
  rw [dot_sub,dot_sub,dot_smul,h₁] at hv
  rw [abs_le]
  constructor <;> linarith only [ht,abs_le.mp hv,ha.base.mesh,he,
    mul_nonneg (show 0 ≤ H by linarith) (norm_nonneg d)]

theorem Batch.noise_cross (ha : Batch g as d h ε) (he : ε ≤ 1) (hs : ‖d‖ ≤ 1)
    (hH : 1 ≤ H) (hh : h ≤ H) (x : Position) (i j : Fin 3) :
    |(Move.proxy as x).expect (fun u => u.M i*u.M j) -
      ((if i=j then 2*g.z i else 0)-2*g.z i*g.z j)*h| ≤ 7000*(1+H*‖d‖) := by
  let μ := Move.proxy as x
  have heq : μ.expect (fun u => u.M i*u.M j) =
      μ.expect (fun u =>
        ((if i=j then quad (Move.unit (i+1)) u.M + quad (Move.unit (i+2)) u.M
          else (-1)*quad (Move.unit (-(i+j))) u.M) / 4)) := by
    apply expect_eq (proxy_center _ _)
    intro u hu
    unfold total at hu
    fin_cases i <;> fin_cases j <;> norm_num [quad,Move.unit,Fin.reduceAdd,show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide] <;>
      first | ring1 | linear_combination (u.M 0)*hu | linear_combination (u.M 1)*hu |
        linear_combination (u.M 2)*hu
  have ht := ha.trace he hs hH hh x
  change |μ.expect _ - _| ≤ _
  rw [heq,Law.expect_div]
  by_cases hij : i = j
  · have he : 2*g.z j-2*g.z j*g.z j = (side g.z (j+1)+side g.z (j+2))/2 := by
      have ht' := g.normalized
      unfold total at ht'
      fin_cases j <;> norm_num [side,Fin.reduceAdd] <;>
        first | linear_combination -2*g.z 0*ht' | linear_combination -2*g.z 1*ht' |
          linear_combination -2*g.z 2*ht'
    simp only [hij,ite_true,Law.expect_add,he,abs_le]
    constructor <;> linarith only [abs_le.mp (ht (j+1)),abs_le.mp (ht (j+2)),
      mul_nonneg (show 0 ≤ H by linarith) (norm_nonneg d)]
  · have he : side g.z (-(i+j)) = 4*g.z i*g.z j := by
      fin_cases i <;> fin_cases j <;> first | contradiction |
        norm_num [side,Fin.reduceAdd,show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide] <;> ring
    have hh' := ht (-(i+j))
    rw [he] at hh'
    simp only [hij,ite_false,Law.expect_mul,abs_le]
    constructor <;> linarith only [abs_le.mp hh',
      mul_nonneg (show 0 ≤ H by linarith) (norm_nonneg d)]

end BorderRank.Tripod.Capped.Rect
